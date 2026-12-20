module

public import Novikov.BorelConstruction
public import Novikov.ComplexProjectiveHomology
public import Novikov.CupNaturality
public import Novikov.TorusChernDetection
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Convexity
open scoped Simplicial Matrix

namespace Novikov.PontryaginDef

section Cap

variable {S T : SSet.{0}} {d : ℕ}

def capAt (H : simplicialCochains S d) (p r : ℕ) (h : p+d=r) :
    freeSimplicialChain S r →ₗ[ℚ] freeSimplicialChain S p :=
  Finsupp.linearCombination ℚ (fun x => H (simplexRestriction S p d r (by omega) x) •
    Finsupp.single (simplexRestriction S 0 p r (by omega) x) 1)

theorem capAt_single (H : simplicialCochains S d) (p r : ℕ) (h : p+d=r) (x : S _⦋r⦌) (a : ℚ) :
    capAt H p r h (Finsupp.single x a)=a • (H (simplexRestriction S p d r (by omega) x) •
      Finsupp.single (simplexRestriction S 0 p r (by omega) x) 1) :=
  Finsupp.linearCombination_single ℚ a x

theorem capAt_natural (f : S ⟶ T) (H : simplicialCochains T d) (p r : ℕ) (h : p+d=r)
    (c : freeSimplicialChain S r) :
    freeSimplicialMap f p (capAt (cochainPullback f H) p r h c)=capAt H p r h (freeSimplicialMap f r c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single x a =>
    rw [capAt_single,freeSimplicialMap_single,capAt_single,map_smul,map_smul,freeSimplicialMap_single]
    unfold cochainPullback
    rw [simplexRestriction_map,simplexRestriction_map]

theorem capAt_boundary (H : simplicialCochains S d) (hH : simplicialCoboundary H=0) (p r : ℕ) (h : p+d=r)
    (c : freeSimplicialChain S (r+1)) :
    freeSimplicialBoundary S p (capAt H (p+1) (r+1) (by omega) c)=
      capAt H p r h (freeSimplicialBoundary S r c) := by
  subst r
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single x a =>
    let front : S _⦋p+1⦌ := simplexRestriction S 0 (p+1) (p+d+1) (by omega) x
    let y : S _⦋d+1⦌ := simplexRestriction S p (d+1) (p+d+1) (by omega) x
    let back : S _⦋d⦌ := simplexRestriction S (p+1) d (p+d+1) (by omega) x
    have hy₀ : S.δ 0 y=back := by
      have h₁ := simplexRestriction_face_within S p d (p+d) le_rfl 0 x
      have h₂ := simplexRestriction_face_before S p d (p+d) le_rfl ⟨p,by omega⟩ le_rfl x
      exact h₁.symm.trans h₂
    have hcocycle : ∑ j : Fin (d+1), (-1 : ℚ)^(j.val+1) * H (S.δ j.succ y)=-H back := by
      have h := congrFun hH y
      change (∑ i : Fin (d+2), (-1 : ℚ)^i.val * H (S.δ i y))=0 at h
      rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,hy₀] at h
      exact eq_neg_of_add_eq_zero_right h
    have low (i : Fin (p+1)) (k : Fin (p+d+2)) (hk : k.val=i.val) :
        simplexRestriction S 0 p (p+d) (by omega) (S.δ k x)=S.δ i.castSucc front ∧
          simplexRestriction S p d (p+d) le_rfl (S.δ k x)=back := by
      have hi := i.isLt
      constructor
      · have h := simplexRestriction_face_within S 0 p (p+d) (by omega) i.castSucc x
        have he : k=(⟨0+(i.castSucc : Fin (p+2)).val,by simp only [Fin.val_castSucc]; omega⟩ : Fin (p+d+2)) := by
          apply Fin.ext
          change k.val=0+i.val
          omega
        rw [he]
        exact h
      · exact simplexRestriction_face_before S p d (p+d) le_rfl k (by omega) x
    have high (j : Fin (d+1)) (k : Fin (p+d+2)) (hk : k.val=p+1+j.val) :
        simplexRestriction S 0 p (p+d) (by omega) (S.δ k x)=S.δ (Fin.last (p+1)) front ∧
          simplexRestriction S p d (p+d) le_rfl (S.δ k x)=S.δ j.succ y := by
      have hj := j.isLt
      constructor
      · have h₁ := simplexRestriction_face_after S 0 p (p+d) (by omega) k (by omega) x
        have h₂ := simplexRestriction_face_within S 0 p (p+d) (by omega) (Fin.last (p+1)) x
        have h₃ := simplexRestriction_face_after S 0 p (p+d) (by omega)
          (⟨0+(Fin.last (p+1)).val,by simp only [Fin.val_last]; omega⟩ : Fin (p+d+2))
          (by change 0+p<0+(p+1); omega) x
        exact h₁.trans (h₃.symm.trans h₂)
      · have h := simplexRestriction_face_within S p d (p+d) le_rfl j.succ x
        have he : k=(⟨p+(j.succ : Fin (d+2)).val,by simp only [Fin.val_succ]; omega⟩ : Fin (p+d+2)) := by
          apply Fin.ext
          change k.val=p+(j.val+1)
          omega
        rw [he]
        exact h
    rw [capAt_single,freeSimplicialBoundary_single,map_sum,map_smul,map_smul,freeSimplicialBoundary_single]
    let G : Fin (p+d+2) → freeSimplicialChain S p := fun i =>
      capAt H p (p+d) rfl ((-1 : ℚ)^i.val • Finsupp.single (S.δ i x) a)
    change a • (H back • ∑ i : Fin (p+2), (-1 : ℚ)^i.val • Finsupp.single (S.δ i front) 1)=∑ i, G i
    let e : Fin ((p+1)+(d+1)) ≃ Fin (p+d+2) := finCongr (by omega)
    rw [←e.sum_comp G,Fin.sum_univ_add (fun i => G (e i))]
    have hl (i : Fin (p+1)) : G (e (Fin.castAdd (d+1) i))=
        a • (H back • ((-1 : ℚ)^i.val • Finsupp.single (S.δ i.castSucc front) 1)) := by
      have hk : (e (Fin.castAdd (d+1) i)).val=i.val := rfl
      obtain ⟨h₁,h₂⟩ := low i _ hk
      dsimp only [G]
      rw [map_smul,capAt_single,h₁,h₂,hk]
      simp only [smul_smul]
      congr 1
      ring
    have hr (j : Fin (d+1)) : G (e (Fin.natAdd (p+1) j))=
        ((-1 : ℚ)^(j.val+1) * H (S.δ j.succ y)) •
          (a • ((-1 : ℚ)^p • Finsupp.single (S.δ (Fin.last (p+1)) front) 1)) := by
      have hk : (e (Fin.natAdd (p+1) j)).val=p+1+j.val := rfl
      obtain ⟨h₁,h₂⟩ := high j _ hk
      dsimp only [G]
      rw [map_smul,capAt_single,h₁,h₂,hk]
      simp only [smul_smul]
      congr 1
      rw [show p+1+j.val=p+(j.val+1) by omega,pow_add]
      ring
    simp only [hl,hr]
    rw [←Finset.sum_smul,hcocycle,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,smul_add,Finset.smul_sum]
    congr 1
    simp only [smul_smul]
    congr 1
    rw [pow_succ]
    ring

end Cap

open scoped Matrix.Norms.L2Operator in
theorem unitary_joined_one {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) ℂ)) : Joined 1 u := by
  have hfin : (spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)).Finite := Matrix.finite_spectrum _
  have hbad : ((fun w : Circle => -(w : ℂ)) ⁻¹' spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)).Finite :=
    hfin.preimage (fun a _ b _ h => Circle.coe_injective (neg_injective h))
  have : Infinite (Set.Ioc (0 : ℝ) 1) := Set.Ioc.infinite zero_lt_one
  have : Infinite Circle :=
    Infinite.of_injective (fun x : Set.Ioc (0 : ℝ) 1 => Circle.exp x.val) (fun a b h => by
      have hp := Real.two_le_pi
      apply Subtype.ext
      have ha := Circle.arg_exp (x := a.val) (by linarith [a.property.1,Real.pi_pos]) (by linarith [a.property.2])
      have hb := Circle.arg_exp (x := b.val) (by linarith [b.property.1,Real.pi_pos]) (by linarith [b.property.2])
      rw [←ha,←hb]
      exact congrArg (fun z : Circle => Complex.arg z) h)
  obtain ⟨w,hw⟩ := hbad.exists_notMem
  have hunit (z : Circle) : (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)∈unitary (Matrix (Fin n) (Fin n) ℂ) := by
    have h₁ : star (z : ℂ) * (z : ℂ)=1 := by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Circle.normSq_coe,Complex.ofReal_one]
    have h₂ : (z : ℂ) * star (z : ℂ)=1 := (mul_comm _ _).trans h₁
    rw [Unitary.mem_iff]
    constructor
    · rw [star_smul,star_one,smul_mul_smul_comm,one_mul,h₁,one_smul]
    · rw [star_smul,star_one,smul_mul_smul_comm,one_mul,h₂,one_smul]
  have hw₂ : (w : ℂ) * star (w : ℂ)=1 := by
    rw [mul_comm,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Circle.normSq_coe,Complex.ofReal_one]
  let c : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨(w : ℂ) • 1,hunit w⟩
  have h₁ : Joined 1 c := by
    refine ⟨⟨⟨fun t => ⟨((Circle.exp (t.val * Complex.arg w) : Circle) : ℂ) • 1,hunit _⟩,?_⟩,?_,?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_subtype_val.mul continuous_const))).smul continuous_const
    · apply Subtype.ext
      change ((Circle.exp (0 * Complex.arg w) : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)=1
      rw [zero_mul,Circle.exp_zero,Circle.coe_one,one_smul]
    · apply Subtype.ext
      change ((Circle.exp (1 * Complex.arg w) : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)=(w : ℂ) • 1
      rw [one_mul,Circle.exp_arg]
  let v : unitary (Matrix (Fin n) (Fin n) ℂ) := star c * u
  have hv : (v : Matrix (Fin n) (Fin n) ℂ)=star (w : ℂ) • (u : Matrix (Fin n) (Fin n) ℂ) := by
    change star ((w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * (u : Matrix (Fin n) (Fin n) ℂ)=_
    rw [star_smul,star_one,smul_mul_assoc,one_mul]
  have hm : (u : Matrix (Fin n) (Fin n) ℂ)=(w : ℂ) • (v : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hv,smul_smul,hw₂,one_smul]
  have hslit : spectrum ℂ (v : Matrix (Fin n) (Fin n) ℂ)⊆Complex.slitPlane := by
    intro z hz
    have hz₁ : ‖z‖=1 := mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary v.property hz)
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun harg => ?_,fun h0 => ?_⟩
    · have hzm : z= -1 := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        rw [hz₁,harg,Complex.ofReal_one,one_mul,Complex.exp_pi_mul_I] at h
        exact h.symm
      apply hw
      change -(w : ℂ)∈spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)
      have h := spectrum.smul_mem_smul_iff (a := (v : Matrix (Fin n) (Fin n) ℂ)) (s := (-1 : ℂ))
        (r := Units.mk0 (w : ℂ) (Circle.coe_ne_zero w))
      have h' := h.mpr (by rw [←hzm]; exact hz)
      change (w : ℂ) • (-1 : ℂ)∈spectrum ℂ ((w : ℂ) • (v : Matrix (Fin n) (Fin n) ℂ)) at h'
      rw [←hm,smul_eq_mul,mul_neg_one] at h'
      exact h'
    · rw [h0,norm_zero] at hz₁
      exact zero_ne_one hz₁
  have h₂ : Joined 1 v :=
    Unitary.joined 1 v ((Unitary.spectrum_subset_slitPlane_iff_norm_lt_two v.property).mp hslit)
  have h₃ : Joined c u := by
    have h : Joined (c * 1) (c * v) := ⟨h₂.somePath.map (continuous_const.mul continuous_id)⟩
    have he : c * v=u := by
      dsimp only [v]
      rw [←mul_assoc,Unitary.mul_star_self,one_mul]
    rwa [mul_one,he] at h
  exact h₁.trans h₃

theorem unitaryMatrices_joined {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ) : Joined 1 u :=
  unitary_joined_one u

def unitaryProjective {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) (p : ComplexProjectiveSpace n) :
    ComplexProjectiveSpace n :=
  ⟨g.val*p.val*star g.val,by
    obtain ⟨v,hv⟩ := p.property
    have hsum (w : Fin n → ℂ) : ((∑ i,Complex.normSq (w i) : ℝ) : ℂ)=star w ⬝ᵥ w := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_conj_mul_self)
    have hg : star g.val*g.val=1 := Matrix.UnitaryGroup.star_mul_self g
    have hnorm : ∑ i,Complex.normSq ((g.val *ᵥ v.val) i)=1 := by
      apply Complex.ofReal_injective
      rw [hsum,Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
        ←Matrix.star_eq_conjTranspose,hg,Matrix.one_mulVec,←hsum,v.property]
    refine ⟨⟨g.val *ᵥ v.val,hnorm⟩,?_⟩
    change Matrix.vecMulVec (g.val *ᵥ v.val) (star (g.val *ᵥ v.val))=g.val*p.val*star g.val
    rw [←hv,Matrix.star_mulVec,←Matrix.star_eq_conjTranspose]
    change _=g.val*Matrix.vecMulVec v.val (star v.val)*star g.val
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]⟩

theorem unitaryProjective_one {n : ℕ} (p : ComplexProjectiveSpace n) : unitaryProjective 1 p=p := by
  apply Subtype.ext
  change (1 : Matrix (Fin n) (Fin n) ℂ)*p.val*star (1 : Matrix (Fin n) (Fin n) ℂ)=p.val
  rw [star_one,one_mul,mul_one]

theorem unitaryProjective_mul {n : ℕ} (g h : Matrix.unitaryGroup (Fin n) ℂ) (p : ComplexProjectiveSpace n) :
    unitaryProjective (g*h) p=unitaryProjective g (unitaryProjective h p) := by
  apply Subtype.ext
  change (g.val*h.val)*p.val*star (g.val*h.val)=g.val*(h.val*p.val*star h.val)*star g.val
  simp only [star_mul,mul_assoc]

theorem unitaryProjective_continuous {n : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → Matrix.unitaryGroup (Fin n) ℂ} {p : X → ComplexProjectiveSpace n}
    (hg : Continuous g) (hp : Continuous p) : Continuous (fun x => unitaryProjective (g x) (p x)) := by
  apply Continuous.subtype_mk
  exact (((continuous_subtype_val.comp hg).matrix_mul (continuous_subtype_val.comp hp)).matrix_mul
    (continuous_star.comp (continuous_subtype_val.comp hg)))

instance (priority := high) (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (ComplexProjectiveSpace n) where
  smul := unitaryProjective
  one_smul := unitaryProjective_one
  mul_smul := unitaryProjective_mul

instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (ComplexProjectiveSpace n) :=
  ⟨unitaryProjective_continuous continuous_fst continuous_snd⟩

instance (n : ℕ) : PathConnectedSpace (Matrix.unitaryGroup (Fin n) ℂ) where
  nonempty := ⟨1⟩
  joined a b := (unitaryMatrices_joined a).symm.trans (unitaryMatrices_joined b)

abbrev flagBase (n : ℕ) : SSet.{0} := monoidClassifying (Matrix.unitaryGroup (Fin n) ℂ)

abbrev flagFiber (n : ℕ) : SSet.{0} := borelFiber (ComplexProjectiveSpace n)

abbrev flagBorel (n : ℕ) : SSet.{0} := borelSpace (Matrix.unitaryGroup (Fin n) ℂ) (ComplexProjectiveSpace n)

abbrev flagProjection (n : ℕ) : flagBorel n ⟶ flagBase n :=
  borelProjection (Matrix.unitaryGroup (Fin n) ℂ) (ComplexProjectiveSpace n)

abbrev flagProduct (n : ℕ) (a : SimplexCategory) : SSet.{0} := borelProduct (ComplexProjectiveSpace n) a

theorem flagProduct_homology (n : ℕ) (a : SimplexCategory) (k : ℕ) :
    Function.Bijective (freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (flagFiber n)) k) :=
  simplicialProductSnd_homology_bijective _ a k

theorem flagProduct_acyclic (m : ℕ) (a : SimplexCategory) (k : ℕ) (hk : 2*m<k)
    (w : (freeSimplicialComplex (flagProduct (m+1) a)).X k)
    (hw : (freeSimplicialComplex (flagProduct (m+1) a)).d k (k-1) w=0) :
    ∃ b : (freeSimplicialComplex (flagProduct (m+1) a)).X (k+1),
      (freeSimplicialComplex (flagProduct (m+1) a)).d (k+1) k b=w := by
  let u : simplicialCycles (flagProduct (m+1) a) k := ⟨w,LinearMap.mem_ker.mpr hw⟩
  have h : chainClass (freeSimplicialComplex (flagProduct (m+1) a)) k u=0 := by
    apply (flagProduct_homology (m+1) a k).injective
    have hz : IsZero ((freeSimplicialComplex (flagFiber (m+1))).homology k) :=
      IsZero.of_iso (complexProjectiveHomologyOffDegree m k (Or.inr hk))
        (freeSingularHomologyIso (complexProjectiveTop m) k)
    have : Subsingleton ((freeSimplicialComplex (flagFiber (m+1))).homology k) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact Subsingleton.elim _ _
  exact (chainClass_zero_iff_boundary _ _ u).mp h

theorem flag_complex_d (T : SSet.{0}) (q : ℕ) (c : freeSimplicialChain T (q+1)) :
    (freeSimplicialComplex T).d (q+1) q c=freeSimplicialBoundary T q c := by
  rw [freeSimplicialComplex_d]
  rfl

def flagFaceSum {n : ℕ} (p q : ℕ)
    (X : ∀ _ : (flagBase n) _⦋p⦌, freeSimplicialChain (flagProduct n ⦋p⦌) q) (σ : (flagBase n) _⦋p+1⦌) :
    freeSimplicialChain (flagProduct n ⦋p+1⦌) q :=
  ∑ i : Fin (p+2), (-1 : ℚ)^i.val •
    freeSimplicialMap (borelTransition σ (SimplexCategory.δ i)) q (X ((flagBase n).δ i σ))

theorem flag_edge_boundary (m : ℕ) (σ : (flagBase (m+1)) _⦋1⦌)
    (z : simplicialCycles (flagFiber (m+1)) (2*m)) :
    ∃ b : freeSimplicialChain (flagProduct (m+1) ⦋1⦌) (2*m+1),
      freeSimplicialBoundary (flagProduct (m+1) ⦋1⦌) (2*m) b=
        flagFaceSum 0 (2*m) (fun _ => freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (2*m) z.1) σ := by
  let d := 2*m
  let f₀ := borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌ ≫ borelTransition σ (SimplexCategory.δ 0)
  let f₁ := borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌ ≫ borelTransition σ (SimplexCategory.δ 1)
  let u : simplicialCycles (flagProduct (m+1) ⦋1⦌) d :=
    simplicialCycleMap f₀ d z-simplicialCycleMap f₁ d z
  have hu : chainClass (freeSimplicialComplex (flagProduct (m+1) ⦋1⦌)) d u=0 := by
    apply (flagProduct_homology (m+1) ⦋1⦌ d).injective
    dsimp only [u]
    rw [map_zero,map_sub,map_sub,simplicialCycleMap_class,simplicialCycleMap_class,
      ←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,sub_eq_zero]
    let t : SimplexWeight ⦋1⦌ := simplexWeightsMap (SimplexCategory.δ (0 : Fin 2))
      (default : SimplexWeight ⦋0⦌)
    let g : Matrix.unitaryGroup (Fin (m+1)) ℂ :=
      barArrow σ 0 ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) (Fin.zero_le _) t
    have e₀ : f₀ ≫ simplicialProductSnd _ _=TopCat.toSSet.map (borelActionMap (F := ComplexProjectiveSpace (m+1)) g⁻¹) := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro s
      apply (TopCat.toSSetObjEquiv (TopCat.of (ComplexProjectiveSpace (m+1))) q).injective
      apply ContinuousMap.ext
      intro y
      change borelValue ((borelTransition σ (SimplexCategory.δ 0)).app q
        ((borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌).app q s)).2 y=unitaryProjective g⁻¹ (borelValue s y)
      rw [borelTransition_value]
      have ht : simplexWeightsMap (SimplexCategory.δ (0 : Fin 2))
          (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} ((borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌).app q s).1) y)=t :=
        congrArg _ (Subsingleton.elim _ _)
      exact congrArg (fun w => unitaryProjective (barArrow σ 0
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) (Fin.zero_le _) w)⁻¹ (borelValue s y)) ht
    have e₁ : f₁ ≫ simplicialProductSnd _ _=𝟙 _ := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro s
      apply (TopCat.toSSetObjEquiv (TopCat.of (ComplexProjectiveSpace (m+1))) q).injective
      apply ContinuousMap.ext
      intro y
      change borelValue ((borelTransition σ (SimplexCategory.δ 1)).app q
        ((borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌).app q s)).2 y=borelValue s y
      rw [borelTransition_value]
      change unitaryProjective (barArrow σ 0 0 (Fin.zero_le _)
        (simplexWeightsMap (SimplexCategory.δ (1 : Fin 2)) (simplexWeightsMap
          (SSet.stdSimplex.objEquiv.{0} ((borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌).app q s).1) y)))⁻¹ (borelValue s y)=
        borelValue s y
      rw [barArrow_self,ContinuousMap.one_apply,inv_one,unitaryProjective_one]
    rw [e₀,e₁,borelActionMap_homology,freeHomologyMap_id_apply]
  obtain ⟨b,hb⟩ := (chainClass_zero_iff_boundary _ _ u).mp hu
  refine ⟨b,(flag_complex_d _ d b).symm.trans (hb.trans ?_)⟩
  have hp (i : Fin 2) : freeSimplicialMap (borelTransition σ (SimplexCategory.δ i)) d
      (freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) d z.1)=
      freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌ ≫ borelTransition σ (SimplexCategory.δ i)) d z.1 :=
    (freeSimplicialMap_comp (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (borelTransition σ (SimplexCategory.δ i)) d z.1).symm
  change freeSimplicialMap f₀ d z.1-freeSimplicialMap f₁ d z.1=
    ∑ i : Fin 2, (-1 : ℚ)^i.val • freeSimplicialMap (borelTransition σ (SimplexCategory.δ i)) d
      (freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) d z.1)
  rw [Fin.sum_univ_two,hp,hp]
  change _=(-1 : ℚ)^0 • freeSimplicialMap f₀ d z.1+(-1 : ℚ)^1 • freeSimplicialMap f₁ d z.1
  rw [pow_zero,pow_one,one_smul,neg_one_smul,←sub_eq_add_neg]

theorem flag_lift (m : ℕ) (z : simplicialCycles (flagFiber (m+1)) (2*m)) :
    ∃ X : ∀ p (_ : (flagBase (m+1)) _⦋p⦌), freeSimplicialChain (flagProduct (m+1) ⦋p⦌) (2*m+p),
      (∀ σ, X 0 σ=(freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (2*m) z.1 :
        freeSimplicialChain (flagProduct (m+1) ⦋0⦌) (2*m))) ∧
      ∀ p σ, freeSimplicialBoundary (flagProduct (m+1) ⦋p+1⦌) (2*m+p) (X (p+1) σ)=
        flagFaceSum p (2*m+p) (X p) σ := by
  let S := flagBase (m+1)
  let A := borelFiberFunctor (Matrix.unitaryGroup (Fin (m+1)) ℂ) (ComplexProjectiveSpace (m+1)) ⋙ freeSimplicialFunctor
  let x₀ (σ : S _⦋0⦌) : (carriedChains S A σ).X (2*m+0) :=
    (freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (2*m) z.1 :
      freeSimplicialChain (flagProduct (m+1) ⦋0⦌) (2*m))
  have h₁ (σ : S _⦋1⦌) : ∃ b : (carriedChains S A σ).X (2*m+1),
      (carriedChains S A σ).d (2*m+1) (2*m+0) b=0+(1 : ℚ) • carriedBoundary S A 0 (2*m+0) x₀ σ := by
    obtain ⟨b,hb⟩ := flag_edge_boundary m σ z
    refine ⟨b,(flag_complex_d _ (2*m) b).trans (hb.trans ?_)⟩
    rw [zero_add,one_smul]
    rfl
  have hex (p : ℕ) (σ : S _⦋p+2⦌) (w : (carriedChains S A σ).X (2*m+(p+1)))
      (hw : (carriedChains S A σ).d (2*m+(p+1)) (2*m+p) w=0) :
      ∃ b : (carriedChains S A σ).X (2*m+(p+2)),
        (carriedChains S A σ).d (2*m+(p+2)) (2*m+(p+1)) b=w :=
    flagProduct_acyclic m ⦋p+2⦌ (2*m+(p+1)) (by omega) w hw
  have h0 (p q : ℕ) (σ : S _⦋p+1⦌) : carriedBoundary S A p q (fun _ => 0) σ=0 := by
    unfold carriedBoundary
    exact Finset.sum_eq_zero (fun i _ =>
      (congrArg _ (map_zero (carriedPush S A σ (SimplexCategory.δ i) q))).trans (smul_zero _))
  obtain ⟨X,hX₀,hX⟩ := carried_solve S A (fun p => 2*m+p) 1 (fun _ _ => 0) x₀ h₁
    (fun p σ => by
      change (carriedChains S A σ).d (2*m+(p+1)) (2*m+p) 0+
        (1 : ℚ) • carriedBoundary S A (p+1) (2*m+p) (fun _ => 0) σ=0
      rw [h0,map_zero,smul_zero,add_zero]) hex
  refine ⟨X,fun σ => congrFun hX₀ σ,fun p σ => ?_⟩
  have h : (carriedChains S A σ).d (2*m+(p+1)) (2*m+p) (X (p+1) σ)=
      0+(1 : ℚ) • carriedBoundary S A p (2*m+p) (X p) σ := hX p σ
  rw [zero_add,one_smul] at h
  exact (flag_complex_d _ (2*m+p) (X (p+1) σ)).symm.trans h

def standardFundamental (p : ℕ) : freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) p :=
  Finsupp.single (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋p⦌)) 1

def standardFaceSum (S : SSet.{0}) (p q : ℕ)
    (X : ∀ _ : S _⦋p⦌, freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) q) (σ : S _⦋p+1⦌) :
    freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p+1⦌) q :=
  ∑ i : Fin (p+2), (-1 : ℚ)^i.val •
    freeSimplicialMap (SSet.stdSimplex.{0}.map (SimplexCategory.δ i)) q (X (S.δ i σ))

theorem standardFaceSum_smul (S : SSet.{0}) (p q : ℕ) (a : ℚ)
    (X : ∀ _ : S _⦋p⦌, freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) q) (σ : S _⦋p+1⦌) :
    standardFaceSum S p q (fun τ => a • X τ) σ=a • standardFaceSum S p q X σ := by
  unfold standardFaceSum
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    (congrArg _ (map_smul (freeSimplicialMap (SSet.stdSimplex.{0}.map (SimplexCategory.δ i)) q) a
      (X (S.δ i σ)))).trans (smul_comm _ _ _))

theorem standardFaceSum_sub (S : SSet.{0}) (p q : ℕ)
    (X Y : ∀ _ : S _⦋p⦌, freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) q) (σ : S _⦋p+1⦌) :
    standardFaceSum S p q (fun τ => X τ-Y τ) σ=standardFaceSum S p q X σ-standardFaceSum S p q Y σ := by
  unfold standardFaceSum
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ =>
    (congrArg _ (map_sub (freeSimplicialMap (SSet.stdSimplex.{0}.map (SimplexCategory.δ i)) q)
      (X (S.δ i σ)) (Y (S.δ i σ)))).trans (smul_sub _ _ _))

theorem standardFundamental_boundary (S : SSet.{0}) (p : ℕ) (σ : S _⦋p+1⦌) :
    freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) p (standardFundamental (p+1))=
      standardFaceSum S p p (fun _ => standardFundamental p) σ := by
  refine (freeSimplicialBoundary_single _ p _ _).trans ?_
  unfold standardFaceSum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg (fun t => (-1 : ℚ)^i.val • t) ?_
  exact (freeSimplicialMap_single (SSet.stdSimplex.{0}.map (SimplexCategory.δ i)) p
    (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋p⦌)) 1).symm

theorem standardFundamental_homotopy (S : SSet.{0}) (κ : ℚ)
    (c : ∀ p (_ : S _⦋p⦌), freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) p)
    (hc : ∀ p σ, freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) p (c (p+1) σ)=
      standardFaceSum S p p (c p) σ)
    (hc₀ : ∀ σ, c 0 σ=κ • standardFundamental 0) :
    ∃ J : ∀ p (_ : S _⦋p⦌), freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) (p+1),
      ∀ p σ, c (p+1) σ=κ • standardFundamental (p+1)+
        freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) (p+1) (J (p+1) σ)+
          standardFaceSum S p (p+1) (J p) σ := by
  let B := baseFunctor S ⋙ freeSimplicialFunctor
  have h0 (p q : ℕ) (σ : S _⦋p+1⦌) : carriedBoundary S B p q (fun _ => 0) σ=0 := by
    unfold carriedBoundary
    exact Finset.sum_eq_zero (fun i _ =>
      (congrArg _ (map_zero (carriedPush S B σ (SimplexCategory.δ i) q))).trans (smul_zero _))
  let y (p : ℕ) (σ : S _⦋p+1⦌) : (carriedChains S B σ).X (p+1) :=
    (c (p+1) σ-κ • standardFundamental (p+1) : freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p+1⦌) (p+1))
  have h₁ (σ : S _⦋1⦌) : ∃ b : (carriedChains S B σ).X 2,
      (carriedChains S B σ).d 2 1 b=y 0 σ+(-1 : ℚ) • carriedBoundary S B 0 1 (fun _ => 0) σ := by
    rw [h0,smul_zero,add_zero]
    apply (standardSimplex_contraction ⦋1⦌).cycle 0
    refine (flag_complex_d (SSet.stdSimplex.{0}.obj ⦋1⦌) 0 (c 1 σ-κ • standardFundamental 1)).trans ?_
    have he : c 0=fun _ => κ • standardFundamental 0 := funext hc₀
    rw [map_sub,map_smul,hc 0 σ,standardFundamental_boundary S 0 σ,he,standardFaceSum_smul]
    exact sub_self _
  have hy (p : ℕ) (σ : S _⦋p+2⦌) : (carriedChains S B σ).d (p+2) (p+1) (y (p+1) σ)+
      (-1 : ℚ) • carriedBoundary S B (p+1) (p+1) (y p) σ=0 := by
    have e : (carriedChains S B σ).d (p+2) (p+1) (y (p+1) σ)=
        freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+2⦌) (p+1)
          (c (p+2) σ-κ • standardFundamental (p+2)) :=
      flag_complex_d _ (p+1) _
    refine (congrArg (·+(-1 : ℚ) • carriedBoundary S B (p+1) (p+1) (y p) σ) e).trans ?_
    change freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+2⦌) (p+1)
        (c (p+2) σ-κ • standardFundamental (p+2))+
      (-1 : ℚ) • standardFaceSum S (p+1) (p+1) (fun τ => c (p+1) τ-κ • standardFundamental (p+1)) σ=0
    rw [standardFaceSum_sub,standardFaceSum_smul,map_sub,map_smul,hc (p+1) σ,
      standardFundamental_boundary S (p+1) σ,neg_one_smul,add_neg_cancel]
  obtain ⟨J,_,hJ⟩ := carried_solve S B (fun p => p+1) (-1) y (fun _ => 0) h₁ hy
    (fun p σ w hw => (standardSimplex_contraction ⦋p+2⦌).cycle (p+1) w hw)
  refine ⟨J,fun p σ => ?_⟩
  have e : freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) (p+1) (J (p+1) σ)=
      (c (p+1) σ-κ • standardFundamental (p+1))+(-1 : ℚ) • standardFaceSum S p (p+1) (J p) σ :=
    (flag_complex_d _ (p+1) (J (p+1) σ)).symm.trans (hJ p σ)
  rw [e,neg_one_smul]
  abel

theorem surjective_of_transfer {S T : SSet.{0}} (π : T ⟶ S) (d : ℕ) (H : simplicialCochains T d)
    (hH : simplicialCoboundary H=0)
    (Tbar : ∀ p, freeSimplicialChain S p →ₗ[ℚ] freeSimplicialChain T (d+p))
    (hTbar : ∀ p w, freeSimplicialBoundary T (d+p) (Tbar (p+1) w)=Tbar p (freeSimplicialBoundary S p w))
    (κ : ℚ) (hκ : κ≠0)
    (c : ∀ p (_ : S _⦋p⦌), freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋p⦌) p)
    (hc : ∀ p σ, freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) p (c (p+1) σ)=
      standardFaceSum S p p (c p) σ)
    (hc₀ : ∀ σ, c 0 σ=κ • standardFundamental 0)
    (hcap : ∀ p σ, freeSimplicialMap π p (capAt H p (d+p) (Nat.add_comm p d) (Tbar p (Finsupp.single σ 1)))=
      freeSimplicialMap (elementSimplex (carriedElement S σ)) p (c p σ))
    (k : ℕ) : Function.Surjective (freeHomologyMap π k) := by
  obtain ⟨J,hJ⟩ := standardFundamental_homotopy S κ c hc hc₀
  let h (p : ℕ) : freeSimplicialChain S p →ₗ[ℚ] freeSimplicialChain S (p+1) :=
    Finsupp.linearCombination ℚ (fun σ : S _⦋p⦌ =>
      freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1) (J p σ))
  have lc {α M : Type} [AddCommGroup M] [Module ℚ M] (u : α → M) (a : α) :
      Finsupp.linearCombination ℚ u (Finsupp.single a 1)=u a :=
    (Finsupp.linearCombination_single ℚ 1 a).trans (one_smul ℚ _)
  have ext_single {α M : Type} [AddCommGroup M] [Module ℚ M] (a b : (α →₀ ℚ) →ₗ[ℚ] M)
      (hab : ∀ x, a (Finsupp.single x 1)=b (Finsupp.single x 1)) (c : α →₀ ℚ) : a c=b c := by
    have he : a=b := Finsupp.lhom_ext' (fun x => LinearMap.ext_ring (hab x))
    rw [he]
  have hιs (p : ℕ) (σ : S _⦋p⦌) :
      freeSimplicialMap (elementSimplex (carriedElement S σ)) p (standardFundamental p)=
        Finsupp.single σ 1 := by
    refine (freeSimplicialMap_single _ _ _ _).trans ?_
    exact congrArg (fun v => Finsupp.single v (1 : ℚ)) (ConcreteCategory.congr_hom (S.map_id _) σ)
  have hJχ (p : ℕ) (σ : S _⦋p+1⦌) (i : Fin (p+2)) :
      freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)
        (freeSimplicialMap (SSet.stdSimplex.{0}.map (SimplexCategory.δ i)) (p+1) (J p (S.δ i σ)))=
      freeSimplicialMap (elementSimplex (carriedElement S (S.δ i σ))) (p+1) (J p (S.δ i σ)) := by
    refine (freeSimplicialMap_comp (SSet.stdSimplex.{0}.map (SimplexCategory.δ i))
      (elementSimplex (carriedElement S σ)) (p+1) _).symm.trans ?_
    have he : SSet.stdSimplex.{0}.map (SimplexCategory.δ i) ≫ elementSimplex (carriedElement S σ)=
        elementSimplex (carriedElement S (S.δ i σ)) := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro θ
      exact ConcreteCategory.congr_hom (S.map_comp (SimplexCategory.δ i).op
        (SSet.stdSimplex.objEquiv.{0} θ).op) σ
    exact congrArg (fun f => freeSimplicialMap f (p+1) (J p (S.δ i σ))) he
  have key (p : ℕ) (w : freeSimplicialChain S (p+1)) :
      freeSimplicialMap π (p+1) (capAt H (p+1) (d+(p+1)) (Nat.add_comm (p+1) d) (Tbar (p+1) w))=
        κ • w+freeSimplicialBoundary S (p+1) (h (p+1) w)+h p (freeSimplicialBoundary S p w) := by
    refine ext_single ((freeSimplicialMap π (p+1)).comp
        ((capAt H (p+1) (d+(p+1)) (Nat.add_comm (p+1) d)).comp (Tbar (p+1))))
      (κ • LinearMap.id+(freeSimplicialBoundary S (p+1)).comp (h (p+1))+
        (h p).comp (freeSimplicialBoundary S p)) (fun σ => ?_) w
    change freeSimplicialMap π (p+1)
        (capAt H (p+1) (d+(p+1)) (Nat.add_comm (p+1) d) (Tbar (p+1) (Finsupp.single σ 1)))=
      κ • Finsupp.single σ 1+freeSimplicialBoundary S (p+1) (h (p+1) (Finsupp.single σ 1))+
        h p (freeSimplicialBoundary S p (Finsupp.single σ 1))
    have e₁ : h (p+1) (Finsupp.single σ 1)=
        freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+2) (J (p+1) σ) := lc _ _
    have e₂ : h p (freeSimplicialBoundary S p (Finsupp.single σ 1))=
        freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)
          (standardFaceSum S p (p+1) (J p) σ) := by
      rw [freeSimplicialBoundary_single,map_sum]
      unfold standardFaceSum
      refine Eq.trans ?_ (map_sum (freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)) _ _).symm
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Eq.trans ?_ (map_smul (freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)) _ _).symm
      rw [map_smul,hJχ]
      exact congrArg (fun t => (-1 : ℚ)^i.val • t) (lc _ _)
    have e₃ : freeSimplicialBoundary S (p+1) (h (p+1) (Finsupp.single σ 1))=
        freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)
          (freeSimplicialBoundary (SSet.stdSimplex.{0}.obj ⦋p+1⦌) (p+1) (J (p+1) σ)) := by
      rw [e₁]
      exact freeSimplicialMap_boundary (elementSimplex (carriedElement S σ)) (p+1) (J (p+1) σ)
    rw [hcap,e₂,e₃,←hιs (p+1) σ,hJ]
    exact (map_add (freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)) _ _).trans
      (congrArg₂ (·+·) ((map_add (freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)) _ _).trans
        (congrArg₂ (·+·) (map_smul (freeSimplicialMap (elementSimplex (carriedElement S σ)) (p+1)) _ _) rfl))
        rfl)
  have key₀ (w : freeSimplicialChain S 0) :
      freeSimplicialMap π 0 (capAt H 0 (d+0) (Nat.add_comm 0 d) (Tbar 0 w))=κ • w := by
    refine ext_single ((freeSimplicialMap π 0).comp ((capAt H 0 (d+0) (Nat.add_comm 0 d)).comp (Tbar 0)))
      (κ • LinearMap.id) (fun σ => ?_) w
    change freeSimplicialMap π 0 (capAt H 0 (d+0) (Nat.add_comm 0 d) (Tbar 0 (Finsupp.single σ 1)))=
      κ • Finsupp.single σ 1
    rw [hcap,hc₀,map_smul,hιs]
  have hcyc (n : ℕ) (v : freeSimplicialChain S n) (hv : (freeSimplicialComplex S).d n (n-1) v=0) :
      (freeSimplicialComplex T).d n (n-1) (capAt H n (d+n) (Nat.add_comm n d) (Tbar n v))=0 := by
    cases n with
    | zero =>
      rw [(freeSimplicialComplex T).shape 0 (0-1) (by simp)]
      rfl
    | succ n =>
      have hv' : freeSimplicialBoundary S n v=0 := (flag_complex_d S n v).symm.trans hv
      refine (flag_complex_d _ n _).trans ?_
      refine (capAt_boundary H hH n (d+n) (Nat.add_comm n d) (Tbar (n+1) v)).trans ?_
      rw [hTbar,hv',map_zero,map_zero]
      rfl
  have hfin (n : ℕ) (v : freeSimplicialChain S n) (hv : (freeSimplicialComplex S).d n (n-1) v=0) :
      ∃ b : (freeSimplicialComplex S).X (n+1), (freeSimplicialComplex S).d (n+1) n b=
        freeSimplicialMap π n (capAt H n (d+n) (Nat.add_comm n d) (Tbar n v))-κ • v := by
    cases n with
    | zero =>
      refine ⟨0,?_⟩
      rw [map_zero]
      exact (sub_eq_zero.mpr (key₀ v)).symm
    | succ n =>
      have hv' : freeSimplicialBoundary S n v=0 := (flag_complex_d S n v).symm.trans hv
      refine ⟨h (n+1) v,(flag_complex_d S (n+1) _).trans ?_⟩
      rw [key n v,hv',map_zero,add_zero,add_sub_cancel_left]
  intro y
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex S) k y
  have hw : (freeSimplicialComplex S).d k (k-1) w.1=0 := LinearMap.mem_ker.mp w.2
  let u : simplicialCycles T k :=
    ⟨capAt H k (d+k) (Nat.add_comm k d) (Tbar k w.1),LinearMap.mem_ker.mpr (hcyc k w.1 hw)⟩
  refine ⟨κ⁻¹ • chainClass (freeSimplicialComplex T) k u,?_⟩
  rw [map_smul,←simplicialCycleMap_class]
  have hb : chainClass (freeSimplicialComplex S) k (simplicialCycleMap π k u)=
      chainClass (freeSimplicialComplex S) k (κ • w) := by
    rw [chainClass_eq_iff_boundary]
    exact hfin k w.1 hw
  rw [hb,map_smul,smul_smul,inv_mul_cancel₀ hκ,one_smul]

def flagCap {m : ℕ} (H : simplicialCochains (flagBorel (m+1)) (2*m)) {a : SimplexCategory}
    (σ : (flagBase (m+1)).obj (op a)) (p : ℕ) :
    freeSimplicialChain (flagProduct (m+1) a) (2*m+p) →ₗ[ℚ] freeSimplicialChain (SSet.stdSimplex.{0}.obj a) p :=
  (freeSimplicialMap (simplicialProductFst _ _) p).comp
    (capAt (cochainPullback (borelChart σ) H) p (2*m+p) (Nat.add_comm p (2*m)))

theorem flagCap_boundary {m : ℕ} (H : simplicialCochains (flagBorel (m+1)) (2*m))
    (hH : simplicialCoboundary H=0) {a : SimplexCategory} (σ : (flagBase (m+1)).obj (op a)) (p : ℕ)
    (x : freeSimplicialChain (flagProduct (m+1) a) (2*m+(p+1))) :
    freeSimplicialBoundary (SSet.stdSimplex.{0}.obj a) p (flagCap H σ (p+1) x)=
      flagCap H σ p (freeSimplicialBoundary (flagProduct (m+1) a) (2*m+p) x) := by
  refine (freeSimplicialMap_boundary (simplicialProductFst _ _) p _).trans ?_
  exact congrArg (freeSimplicialMap (simplicialProductFst _ _) p)
    (capAt_boundary (cochainPullback (borelChart σ) H) (cochainPullback_cocycle (borelChart σ) H hH) p
      (2*m+p) (Nat.add_comm p (2*m)) x)

theorem flagCap_transition {m : ℕ} (H : simplicialCochains (flagBorel (m+1)) (2*m)) {a b : SimplexCategory}
    (σ : (flagBase (m+1)).obj (op a)) (θ : b ⟶ a) (p : ℕ)
    (x : freeSimplicialChain (flagProduct (m+1) b) (2*m+p)) :
    flagCap H σ p (freeSimplicialMap (borelTransition σ θ) (2*m+p) x)=
      freeSimplicialMap (SSet.stdSimplex.{0}.map θ) p (flagCap H ((flagBase (m+1)).map θ.op σ) p x) := by
  have hψ : cochainPullback (borelTransition σ θ) (cochainPullback (borelChart σ) H)=
      cochainPullback (borelChart ((flagBase (m+1)).map θ.op σ)) H :=
    congrArg (fun f => cochainPullback f H) (borelTransition_chart σ θ)
  change freeSimplicialMap (simplicialProductFst _ _) p
      (capAt (cochainPullback (borelChart σ) H) p (2*m+p) (Nat.add_comm p (2*m))
        (freeSimplicialMap (borelTransition σ θ) (2*m+p) x))=
    freeSimplicialMap (SSet.stdSimplex.{0}.map θ) p (freeSimplicialMap (simplicialProductFst _ _) p
      (capAt (cochainPullback (borelChart ((flagBase (m+1)).map θ.op σ)) H) p (2*m+p)
        (Nat.add_comm p (2*m)) x))
  rw [←capAt_natural (borelTransition σ θ) (cochainPullback (borelChart σ) H) p (2*m+p) (Nat.add_comm p (2*m)),
    hψ,←freeSimplicialMap_comp]
  exact freeSimplicialMap_comp (simplicialProductFst (SSet.stdSimplex.{0}.obj b) (flagFiber (m+1)))
    (SSet.stdSimplex.{0}.map θ) p _

theorem flagCap_vertex {m : ℕ} (H : simplicialCochains (flagBorel (m+1)) (2*m))
    (σ : (flagBase (m+1)) _⦋0⦌) (w : freeSimplicialChain (flagFiber (m+1)) (2*m+0)) :
    flagCap H σ 0 (freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (2*m+0) w)=
      simplicialFreeEval H (freeSimplicialMap (borelFiberInclusion (Matrix.unitaryGroup (Fin (m+1)) ℂ) (ComplexProjectiveSpace (m+1))) (2*m+0) w) •
        standardFundamental 0 := by
  have hpull : cochainPullback (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (cochainPullback (borelChart σ) H)=
      cochainPullback (borelFiberInclusion (Matrix.unitaryGroup (Fin (m+1)) ℂ) (ComplexProjectiveSpace (m+1))) H :=
    congrArg (fun f => cochainPullback f H) (borelVertexInclusion_chart σ)
  change freeSimplicialMap (simplicialProductFst _ _) 0
      (capAt (cochainPullback (borelChart σ) H) 0 (2*m+0) (Nat.add_comm 0 (2*m))
        (freeSimplicialMap (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (2*m+0) w))=_
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero,zero_smul]
  | add a b ha hb => simp only [map_add,ha,hb,add_smul]
  | single y r =>
    rw [←capAt_natural (borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌) (cochainPullback (borelChart σ) H) 0 (2*m+0)
      (Nat.add_comm 0 (2*m)),hpull,capAt_single]
    simp only [map_smul,freeSimplicialMap_single,simplicialFreeEval_single]
    have hb : simplexRestriction (flagFiber (m+1)) 0 (2*m) (2*m+0) (Nat.add_comm 0 (2*m)).le y=y := by
      have he : simplexInterval 0 (2*m) (2*m+0) (Nat.add_comm 0 (2*m)).le=𝟙 ⦋2*m⦌ := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        apply Fin.ext
        exact Nat.zero_add _
      unfold simplexRestriction
      rw [he]
      exact ConcreteCategory.congr_hom ((flagFiber (m+1)).map_id _) y
    have hv : (simplicialProductFst (SSet.stdSimplex.{0}.obj ⦋0⦌) (flagFiber (m+1))).app _
        ((borelVertexInclusion (ComplexProjectiveSpace (m+1)) ⦋0⦌).app _
          (simplexRestriction (flagFiber (m+1)) 0 0 (2*m+0) (Nat.zero_le _) y))=
        SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌) := by
      apply SSet.stdSimplex.objEquiv.{0}.injective
      exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
    exact (smul_smul _ _ _).trans (congrArg₂
      (fun (a : ℚ) (s : freeSimplicialChain (SSet.stdSimplex.{0}.obj ⦋0⦌) 0) => a • s)
      (congrArg (fun t => r * cochainPullback (borelFiberInclusion (Matrix.unitaryGroup (Fin (m+1)) ℂ) (ComplexProjectiveSpace (m+1))) H t) hb)
      ((freeSimplicialMap_single _ _ _ _).trans (congrArg (fun v => Finsupp.single v (1 : ℚ)) hv)))

theorem flagProjection_homology_surjective (m : ℕ) (H : simplicialCochains (flagBorel (m+1)) (2*m))
    (hH : simplicialCoboundary H=0) (z : simplicialCycles (flagFiber (m+1)) (2*m))
    (hκ : simplicialFreeEval H (freeSimplicialMap (borelFiberInclusion (Matrix.unitaryGroup (Fin (m+1)) ℂ) (ComplexProjectiveSpace (m+1))) (2*m) z.1)≠0) (k : ℕ) :
    Function.Surjective (freeHomologyMap (flagProjection (m+1)) k) := by
  obtain ⟨X,hX₀,hX⟩ := flag_lift m z
  let Tbar (p : ℕ) : freeSimplicialChain (flagBase (m+1)) p →ₗ[ℚ]
      freeSimplicialChain (flagBorel (m+1)) (2*m+p) :=
    Finsupp.linearCombination ℚ (fun σ : (flagBase (m+1)) _⦋p⦌ =>
      freeSimplicialMap (borelChart σ) (2*m+p) (X p σ))
  have lc (p : ℕ) (σ : (flagBase (m+1)) _⦋p⦌) :
      Tbar p (Finsupp.single σ 1)=freeSimplicialMap (borelChart σ) (2*m+p) (X p σ) :=
    (Finsupp.linearCombination_single ℚ 1 σ).trans (one_smul ℚ _)
  have hTbar (p : ℕ) (w : freeSimplicialChain (flagBase (m+1)) (p+1)) :
      freeSimplicialBoundary (flagBorel (m+1)) (2*m+p) (Tbar (p+1) w)=
        Tbar p (freeSimplicialBoundary (flagBase (m+1)) p w) := by
    have he : (freeSimplicialBoundary (flagBorel (m+1)) (2*m+p)).comp (Tbar (p+1))=
        (Tbar p).comp (freeSimplicialBoundary (flagBase (m+1)) p) := by
      refine Finsupp.lhom_ext' (fun σ => LinearMap.ext_ring ?_)
      change freeSimplicialBoundary (flagBorel (m+1)) (2*m+p) (Tbar (p+1) (Finsupp.single σ 1))=
        Tbar p (freeSimplicialBoundary (flagBase (m+1)) p (Finsupp.single σ 1))
      rw [lc]
      refine (freeSimplicialMap_boundary (borelChart σ) (2*m+p) (X (p+1) σ)).trans ?_
      refine (congrArg (freeSimplicialMap (borelChart σ) (2*m+p)) (hX p σ)).trans ?_
      rw [freeSimplicialBoundary_single,map_sum]
      unfold flagFaceSum
      refine (map_sum (freeSimplicialMap (borelChart σ) (2*m+p)) _ _).trans
        (Finset.sum_congr rfl (fun i _ => ?_))
      refine (map_smul (freeSimplicialMap (borelChart σ) (2*m+p)) _ _).trans ?_
      refine Eq.trans ?_ (map_smul (Tbar p) _ _).symm
      refine congrArg (fun t => (-1 : ℚ)^i.val • t) ?_
      refine Eq.trans ?_ (lc p ((flagBase (m+1)).δ i σ)).symm
      refine (freeSimplicialMap_comp _ _ _ _).symm.trans ?_
      exact congrArg (fun f => freeSimplicialMap f (2*m+p) (X p ((flagBase (m+1)).δ i σ)))
        (borelTransition_chart σ (SimplexCategory.δ i))
    exact LinearMap.congr_fun he w
  refine surjective_of_transfer (flagProjection (m+1)) (2*m) H hH Tbar hTbar _ hκ
    (fun p σ => flagCap H σ p (X p σ)) (fun p σ => ?_) (fun σ => ?_) (fun p σ => ?_) k
  · refine (flagCap_boundary H hH σ p (X (p+1) σ)).trans ?_
    refine (congrArg (flagCap H σ p) (hX p σ)).trans ?_
    unfold flagFaceSum standardFaceSum
    refine (map_sum (flagCap H σ p) _ _).trans (Finset.sum_congr rfl (fun i _ => ?_))
    refine (map_smul (flagCap H σ p) _ _).trans ?_
    exact congrArg (fun t => (-1 : ℚ)^i.val • t) (flagCap_transition H σ (SimplexCategory.δ i) p _)
  · exact (congrArg (flagCap H σ 0) (hX₀ σ)).trans (flagCap_vertex H σ z.1)
  · change freeSimplicialMap (flagProjection (m+1)) p
        (capAt H p (2*m+p) (Nat.add_comm p (2*m)) (Tbar p (Finsupp.single σ 1)))=
      freeSimplicialMap (elementSimplex (carriedElement (flagBase (m+1)) σ)) p
        (freeSimplicialMap (simplicialProductFst _ _) p
          (capAt (cochainPullback (borelChart σ) H) p (2*m+p) (Nat.add_comm p (2*m)) (X p σ)))
    rw [lc,←capAt_natural (borelChart σ) H p (2*m+p) (Nat.add_comm p (2*m))]
    exact (freeSimplicialMap_comp (borelChart σ) (flagProjection (m+1)) p _).symm.trans
      (freeSimplicialMap_comp (simplicialProductFst (SSet.stdSimplex.{0}.obj ⦋p⦌) (flagFiber (m+1)))
        (elementSimplex (carriedElement (flagBase (m+1)) σ)) p _)

end Novikov.PontryaginDef
