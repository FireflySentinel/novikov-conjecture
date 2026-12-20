module

public import Novikov.UnitaryFlagTransfer
public import Novikov.ProjectiveUnitaryLift
public import Novikov.ProjectiveFactorTopClassLocalGenerator

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial Matrix ComplexConjugate

namespace Novikov.PontryaginDef

variable {m : ℕ}

abbrev flagPoint (m : ℕ) : ComplexProjectiveSpace (m+1) := projectiveBasisPoint (Fin.last m)

abbrev projectiveStabilizer (m : ℕ) := MulAction.stabilizer (UnitaryMatrices (m+1)) (flagPoint m)

theorem exists_projective_frame (m k : ℕ) (T : C(SimplexWeight ⦋k⦌,ComplexProjectiveSpace (m+1))) :
    ∃ a : C(SimplexWeight ⦋k⦌,UnitaryMatrices (m+1)), ∀ t, unitaryProjective (a t) (flagPoint m)=T t := by
  obtain ⟨b,hb⟩ := exists_unitary_simplex_lift (Fin.last m) T
  exact ⟨b,fun t => Subtype.ext (hb t)⟩

theorem stabilizerInclusion_homology_surjective (m n : ℕ)
    (h : Function.Surjective (freeHomologyMap (flagProjection (m+1)) n)) :
    Function.Surjective (freeHomologyMap (monoidClassifyingMap
      (stabilizerInclusion (G := UnitaryMatrices (m+1)) (flagPoint m))) n) := by
  intro w
  obtain ⟨u,rfl⟩ := h w
  obtain ⟨v,rfl⟩ := (borelStabilizerMap_homology_bijective (G := UnitaryMatrices (m+1)) (flagPoint m)
    (exists_projective_frame m) n).2 u
  refine ⟨v,?_⟩
  rw [←freeHomologyMap_comp_apply,borelStabilizerMap_projection]

theorem projectiveStabilizer_entries (g : projectiveStabilizer m) (i : Fin (m+1)) (hi : i≠Fin.last m) :
    g.val.val i (Fin.last m)=0 ∧ g.val.val (Fin.last m) i=0 := by
  let l := Fin.last m
  let e : Fin (m+1) → ℂ := Pi.single l 1
  let u := g.val.val
  have he : star e=e := by
    dsimp only [e]
    rw [←Pi.single_star,star_one]
  have hE : (flagPoint m).val=Matrix.vecMulVec e e := by
    rw [projectiveBasisPoint_val]
    change Matrix.vecMulVec e (star e)=_
    rw [he]
  have h : u*(flagPoint m).val*star u=(flagPoint m).val := congrArg Subtype.val g.property
  have hu : star u*u=1 := Matrix.UnitaryGroup.star_mul_self g.val
  have hc : u*(flagPoint m).val=(flagPoint m).val*u := by
    calc u*(flagPoint m).val=u*(flagPoint m).val*(star u*u) := by rw [hu,mul_one]
      _ =(u*(flagPoint m).val*star u)*u := by simp only [mul_assoc]
      _ =(flagPoint m).val*u := by rw [h]
  rw [hE,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at hc
  have hcol : u *ᵥ e=fun k => u k l := by
    exact Matrix.mulVec_single_one u l
  have hrow : e ᵥ* u=fun k => u l k := by
    exact Matrix.single_one_vecMul l u
  have h₀ : e i=0 := Pi.single_eq_of_ne hi 1
  have h₁ : e l=1 := Pi.single_eq_same l 1
  rw [hcol,hrow] at hc
  constructor
  · have := congrFun (congrFun hc i) l
    simp only [Matrix.vecMulVec_apply,h₀,h₁,mul_one,zero_mul] at this
    exact this
  · have := congrFun (congrFun hc l) i
    simp only [Matrix.vecMulVec_apply,h₀,h₁,mul_zero,one_mul] at this
    exact this.symm

theorem projectiveStabilizer_corner (g : projectiveStabilizer m) :
    conj (g.val.val (Fin.last m) (Fin.last m))*g.val.val (Fin.last m) (Fin.last m)=1 := by
  have hu : star g.val.val*g.val.val=1 := Matrix.UnitaryGroup.star_mul_self g.val
  have h := congrFun (congrFun hu (Fin.last m)) (Fin.last m)
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.last m) (fun k _ hk => by
    rw [(projectiveStabilizer_entries g k hk).1,mul_zero]) (fun hk => absurd (Finset.mem_univ _) hk),
    Matrix.one_apply_eq] at h
  exact h

theorem projectiveStabilizer_corner_mul (g h : projectiveStabilizer m) :
    (g*h).val.val (Fin.last m) (Fin.last m)=
      g.val.val (Fin.last m) (Fin.last m)*h.val.val (Fin.last m) (Fin.last m) := by
  change (g.val.val*h.val.val) (Fin.last m) (Fin.last m)=_
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.last m) (fun k _ hk => by
    rw [(projectiveStabilizer_entries g k hk).2,zero_mul]) (fun hk => absurd (Finset.mem_univ _) hk)]

theorem projectiveStabilizer_entry_continuous (i j : Fin (m+1)) :
    Continuous (fun g : projectiveStabilizer m => g.val.val i j) :=
  (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j

def stabilizerCharacter (m : ℕ) : projectiveStabilizer m →ₜ* Circle where
  toFun g := ⟨conj (g.val.val (Fin.last m) (Fin.last m)),mem_sphere_zero_iff_norm.mpr (by
    have h : Complex.normSq (g.val.val (Fin.last m) (Fin.last m))=1 := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
      exact projectiveStabilizer_corner g
    rw [Complex.norm_conj,Complex.norm_def,h,Real.sqrt_one])⟩
  map_one' := by
    apply Subtype.ext
    change conj ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (Fin.last m) (Fin.last m))=1
    rw [Matrix.one_apply_eq,map_one]
  map_mul' g h := by
    apply Subtype.ext
    change conj ((g*h).val.val (Fin.last m) (Fin.last m))=
      conj (g.val.val (Fin.last m) (Fin.last m))*conj (h.val.val (Fin.last m) (Fin.last m))
    rw [projectiveStabilizer_corner_mul,map_mul]
  continuous_toFun :=
    (Complex.continuous_conj.comp (projectiveStabilizer_entry_continuous _ _)).subtype_mk _

def stabilizerUpper (m : ℕ) : projectiveStabilizer m →ₜ* UnitaryMatrices m where
  toFun g := ⟨g.val.val.submatrix Fin.castSucc Fin.castSucc,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hu : star g.val.val*g.val.val=1 := Matrix.UnitaryGroup.star_mul_self g.val
    ext a b
    have h := congrFun (congrFun hu a.castSucc) b.castSucc
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc,
      (projectiveStabilizer_entries g b.castSucc b.castSucc_ne_last).2,mul_zero,add_zero,
      Matrix.one_apply] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Fin.castSucc_inj] at h
    exact h⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.submatrix_one Fin.castSucc (Fin.castSucc_injective m)
  map_mul' g h := by
    apply Subtype.ext
    ext a b
    change (g.val.val*h.val.val) a.castSucc b.castSucc=
      ∑ k : Fin m, g.val.val a.castSucc k.castSucc*h.val.val k.castSucc b.castSucc
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc,
      (projectiveStabilizer_entries g a.castSucc a.castSucc_ne_last).1,zero_mul,add_zero]
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _).subtype_mk _

def stabilizerLower (m : ℕ) : projectiveStabilizer m →ₜ* UnitaryMatrices 1 where
  toFun g := ⟨g.val.val.submatrix (fun _ => Fin.last m) (fun _ => Fin.last m),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b
    rw [Matrix.mul_apply,Fin.sum_univ_one,Subsingleton.elim a b,Matrix.one_apply_eq]
    exact projectiveStabilizer_corner g⟩
  map_one' := by
    apply Subtype.ext
    ext a b
    change (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (Fin.last m) (Fin.last m)=
      (1 : Matrix (Fin 1) (Fin 1) ℂ) a b
    rw [Subsingleton.elim a b,Matrix.one_apply_eq,Matrix.one_apply_eq]
  map_mul' g h := by
    apply Subtype.ext
    ext a b
    change (g*h).val.val (Fin.last m) (Fin.last m)=
      ∑ _ : Fin 1, g.val.val (Fin.last m) (Fin.last m)*h.val.val (Fin.last m) (Fin.last m)
    rw [Fin.sum_univ_one,projectiveStabilizer_corner_mul]
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _).subtype_mk _

theorem unitaryBlockSum_stabilizer (m : ℕ) :
    (unitaryBlockSum m 1).comp ((stabilizerUpper m).prod (stabilizerLower m))=
      stabilizerInclusion (G := UnitaryMatrices (m+1)) (flagPoint m) := by
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  ext i j
  change (unitaryBlockSum m 1 (stabilizerUpper m g,stabilizerLower m g)).val i j=g.val.val i j
  rw [unitaryBlockSum_val]
  have hlast (k : Fin (m+1)) (hk : m≤k.val) : k=Fin.last m :=
    Fin.ext (le_antisymm (Nat.le_of_lt_succ k.isLt) hk)
  have hne (k : Fin (m+1)) (hk : k.val < m) : k≠Fin.last m := fun h => by
    rw [h,Fin.val_last] at hk
    exact lt_irrefl m hk
  split_ifs with h₁ h₂
  · rfl
  · obtain rfl := hlast i h₂.1
    obtain rfl := hlast j h₂.2
    rfl
  · rcases lt_or_ge i.val m with hi | hi
    · have hj : m≤j.val := not_lt.mp (fun hj => h₁ ⟨hi,hj⟩)
      obtain rfl := hlast j hj
      exact (projectiveStabilizer_entries g i (hne i hi)).1.symm
    · have hj : j.val < m := not_le.mp (fun hj => h₂ ⟨hi,hj⟩)
      obtain rfl := hlast i hi
      exact (projectiveStabilizer_entries g j (hne j hj)).2.symm

def flagFramesAtlas (m : ℕ) : (complexProjectiveCircleAtlas (m+1)).chartNerve ⟶
    borelFrames (UnitaryMatrices (m+1)) (flagPoint m) where
  app q := TypeCat.ofHom fun c =>
    let c' : (complexProjectiveCircleAtlas (m+1)).ChartSimplex q.unop := c
    ⟨((trivialClassifyingSimplex (UnitaryMatrices (m+1)) q.unop,c'.baseMap),
      fun i => (projectiveChartFrame (Fin.last m) (c'.charts i)).comp
        ⟨fun t => ⟨c'.baseMap t,c'.image_mem i t⟩,c'.baseMap.continuous.subtype_mk _⟩),fun i t => by
      change unitaryProjective (projectiveChartFrame (Fin.last m) (c'.charts i)
          ⟨c'.baseMap t,c'.image_mem i t⟩) (flagPoint m)=unitaryProjective 1 (c'.baseMap t)
      rw [unitaryProjective_one]
      exact Subtype.ext (projectiveChartFrame_spec _ _ _)⟩
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    let c' : (complexProjectiveCircleAtlas (m+1)).ChartSimplex q.unop := c
    refine Prod.ext (Prod.ext (monoidClassifying_map_trivial θ).symm ?_) rfl
    change c'.baseMap.comp (simplexWeightsMap θ.unop)=
      borelTwist (borelChartTwist (trivialClassifyingSimplex (UnitaryMatrices (m+1)) q.unop) θ.unop)
        (c'.baseMap.comp (simplexWeightsMap θ.unop))
    rw [borelChartTwist_trivial,borelTwist_one]

theorem flagFramesAtlas_classify (m : ℕ) :
    flagFramesAtlas m ≫ borelFramesRetraction (flagPoint m) ≫ monoidClassifyingMap (stabilizerCharacter m)=
      (complexProjectiveCircleAtlas (m+1)).chartNerve_classify ≫ circleBarComparison.hom := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro c
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro t
  let c' : (complexProjectiveCircleAtlas (m+1)).ChartSimplex q.unop := c
  let l := Fin.last m
  let p : ComplexProjectiveSpace (m+1) := c'.baseMap t
  have hp (k : Fin (q.unop.len+1)) : p∈complexProjectiveChartDomain (m+1) (c'.charts k) := c'.image_mem k t
  let τ := complexProjectiveTransitionCircle (c'.charts i) (c'.charts j) ⟨p,hp i,hp j⟩
  let a (k : Fin (q.unop.len+1)) : UnitaryMatrices (m+1) :=
    projectiveChartFrame l (c'.charts k) ⟨p,hp k⟩
  let v (k : Fin (q.unop.len+1)) := complexProjectiveChartLift (c'.charts k) ⟨p,hp k⟩
  have ha (k : Fin (q.unop.len+1)) (n : Fin (m+1)) : (a k).val n l=(v k).val n := by
    have h := congrFun (projectiveChartFrame_mulVec l (c'.charts k) ⟨p,hp k⟩) n
    rw [Matrix.mulVec_single_one] at h
    exact h
  have hτ (n : Fin (m+1)) : (v j).val n=(τ : ℂ)*(v i).val n := by
    have h := complexProjectiveTransitionCircle_section (c'.charts i) (c'.charts j) ⟨p,hp i,hp j⟩
    exact (congrArg (fun w : UnitComplexVector (m+1) => w.val n) h).symm
  have hL : conj ((star (a j).val*(a i).val) l l)=(τ : ℂ) := by
    have hn : ∑ n, conj ((v i).val n)*(v i).val n=1 := by
      have h (n : Fin (m+1)) : conj ((v i).val n)*(v i).val n=(Complex.normSq ((v i).val n) : ℂ) :=
        (Complex.normSq_eq_conj_mul_self).symm
      simp only [h]
      rw [←Complex.ofReal_sum,(v i).property,Complex.ofReal_one]
    rw [Matrix.mul_apply,map_sum]
    have h (n : Fin (m+1)) : conj ((star (a j).val) l n*(a i).val n l)=
        (τ : ℂ)*(conj ((v i).val n)*(v i).val n) := by
      rw [Matrix.star_apply,ha,ha,map_mul,Complex.star_def,Complex.conj_conj,hτ]
      ring
    simp only [h]
    rw [←Finset.mul_sum,hn,mul_one]
  have hR : realCircleHomeomorph (c'.transitionFamily 0 j t-c'.transitionFamily 0 i t)=τ := by
    have h : c'.transitionFamily 0 j t=c'.transitionFamily i j t+c'.transitionFamily 0 i t :=
      congrFun (congrArg DFunLike.coe (rfl : c'.transitionFamily 0 j=c'.transitionFamily 0 j)) t ▸
        (complexProjectiveCircleAtlas (m+1)).transition_trans (c'.charts 0) (c'.charts i) (c'.charts j) p
          (hp 0) (hp i) (hp j)
    rw [h,add_sub_cancel_right]
    exact realCircleHomeomorph.apply_symm_apply τ
  apply Subtype.ext
  change conj ((star (a j).val*(1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)*(a i).val) l l)=
    (realCircleHomeomorph (c'.transitionFamily 0 j t-c'.transitionFamily 0 i t) : ℂ)
  rw [mul_one,hR]
  exact hL

theorem flagProjection_homology_surjective_unitary (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Function.Surjective (freeHomologyMap (flagProjection (m+1)) n) := by
  let C := complexProjectiveChernCover (m+1)
  let g : (C.small : SSet.{0}) ⟶ borelFrames (UnitaryMatrices (m+1)) (flagPoint m) :=
    C.chartSection ≫ flagFramesAtlas m
  let Φ : borelFrames (UnitaryMatrices (m+1)) (flagPoint m) ⟶ circleBarSet :=
    borelFramesRetraction (flagPoint m) ≫ monoidClassifyingMap (stabilizerCharacter m) ≫ circleBarComparison.inv
  have hΦ : g ≫ Φ=C.classifying := by
    have h : (g ≫ Φ)=C.chartSection ≫ (flagFramesAtlas m ≫ borelFramesRetraction (flagPoint m) ≫
        monoidClassifyingMap (stabilizerCharacter m)) ≫ circleBarComparison.inv := by
      simp only [g,Φ,Category.assoc]
    rw [h,flagFramesAtlas_classify,Category.assoc,circleBarComparison.hom_inv_id,Category.comp_id]
    rfl
  have hg : g ≫ borelFramesProjection (flagPoint m)=
      C.small.ι ≫ borelFiberInclusion (UnitaryMatrices (m+1)) (ComplexProjectiveSpace (m+1)) := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  let α : simplicialFreeCohomology circleBarSet (2*m) :=
    simplicialFreeCohomologyClass (circleChernPowerCochain m)
  have hne : rationalEvenPower (TopCat.of (ComplexProjectiveSpace (m+1))) C.firstChern m≠0 :=
    complexProjectiveChernPower_nonzero m hm
  have hpull : simplicialClassPullback C.classifying (2*m) α≠0 := by
    intro h
    apply hne
    apply (C.homologyIso (2*m)).toLinearEquiv.dualMap.injective
    rw [map_zero,C.firstChernPower_free]
    exact h
  obtain ⟨w,hw⟩ : ∃ w, simplicialClassPullback C.classifying (2*m) α w≠0 := by
    by_contra h
    push Not at h
    exact hpull (LinearMap.ext h)
  obtain ⟨y,rfl⟩ := chainClass_surjective (freeSimplicialComplex (C.small : SSet.{0})) (2*m) w
  let e := LinearEquiv.ofBijective (freeHomologyMap (borelFramesProjection (flagPoint m)) (2*m))
    (freeHomologyMap_bijective_of_contractible_fibers _
      (borelFrames_fiber_contraction (G := UnitaryMatrices (m+1)) (flagPoint m) (exists_projective_frame m)) (2*m))
  let β : simplicialFreeCohomology (flagBorel (m+1)) (2*m) :=
    (α.comp (freeHomologyMap Φ (2*m))).comp e.symm.toLinearMap
  let H := simplicialCohomologyRepresentative β
  have hH := simplicialCohomologyRepresentative_cocycle β
  let z : simplicialCycles (flagFiber (m+1)) (2*m) := simplicialCycleMap C.small.ι (2*m) y
  refine flagProjection_homology_surjective m H hH z ?_ n
  let z' := simplicialCycleMap (borelFiberInclusion (UnitaryMatrices (m+1))
    (ComplexProjectiveSpace (m+1))) (2*m) z
  have h₁ : simplicialFreeEval H z'.1=β (chainClass _ (2*m) z') := by
    rw [←simplicialFreeCohomologyClass_eval H hH,simplicialFreeCohomologyClass_representative]
  have h₂ : chainClass (freeSimplicialComplex (flagBorel (m+1))) (2*m) z'=
      freeHomologyMap (borelFramesProjection (flagPoint m)) (2*m) (freeHomologyMap g (2*m) (chainClass _ (2*m) y)) := by
    rw [simplicialCycleMap_class,simplicialCycleMap_class,←freeHomologyMap_comp_apply,
      ←freeHomologyMap_comp_apply,hg]
  change simplicialFreeEval H z'.1≠0
  rw [h₁,h₂]
  change α (freeHomologyMap Φ (2*m) (e.symm (e (freeHomologyMap g (2*m) (chainClass _ (2*m) y)))))≠0
  rw [e.symm_apply_apply,←freeHomologyMap_comp_apply,hΦ]
  rw [simplicialClassPullback_apply_homology] at hw
  exact hw

theorem unitaryBlockSum_homology_surjective (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Function.Surjective (freeHomologyMap (classifyingSum (unitaryBlockSum m 1)) n) := by
  have h : monoidClassifyingMap (stabilizerInclusion (G := UnitaryMatrices (m+1)) (flagPoint m))=
      (classifyingDiagonal _ ≫ simplicialProductMap (monoidClassifyingMap (stabilizerUpper m))
        (monoidClassifyingMap (stabilizerLower m))) ≫ classifyingSum (unitaryBlockSum m 1) := by
    rw [Category.assoc,classifyingSum_diagonal,unitaryBlockSum_stabilizer]
  intro w
  obtain ⟨u,rfl⟩ := stabilizerInclusion_homology_surjective m n
    (flagProjection_homology_surjective_unitary m hm n) w
  rw [h,freeHomologyMap_comp_apply]
  exact ⟨_,rfl⟩

end Novikov.PontryaginDef
