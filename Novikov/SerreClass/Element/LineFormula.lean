module

public import Novikov.SerreClass.Element.LineClass
public import Novikov.SpecialCharacteristic

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory Opposite
open Novikov.PontryaginDef
open scoped Simplicial unitInterval ComplexConjugate

namespace Novikov.Serre

open VectorK

theorem realify_add {l n : Type*} (A B : Matrix l n ℂ) : realify (A+B) = realify A + realify B := by
  unfold realify
  rw [fromBlocks_add]
  congr 1
  all_goals refine Matrix.ext fun i j => ?_
  all_goals simp [add_comm]

theorem realFrame_add {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℂ) :
    realFrame (A+B) = realFrame A + realFrame B := by
  unfold realFrame
  rw [realify_add]
  rfl

theorem torusMatrix (t : Fin 1 → RealCircle) :
    (specialInclude (le_refl (2*1)) (specialRealification 1 (torusUnitaryDiagonal 1 t))).val.val =
      realFrame (Matrix.of fun _ _ : Fin 1 => (realCircleHomeomorph (t 0) : ℂ)) := by
  refine Matrix.ext fun p q => ?_
  have e : (specialInclude (le_refl (2*1))
      (specialRealification 1 (torusUnitaryDiagonal 1 t))).val.val p q =
        (unitaryRealificationMatrix 1 (torusUnitaryDiagonal 1 t)).val p q := by
    rw [specialInclude_val,dite_eq_left ⟨p.2,q.2⟩]
    rfl
  rw [e,unitaryRealificationMatrix_val]
  have d : ∀ i j : Fin 1, (torusUnitaryDiagonal 1 t).val i j =
      (realCircleHomeomorph (t 0) : ℂ) := by
    intro i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact diagonal_apply_eq _ _
  rw [d]
  fin_cases p <;> fin_cases q <;> rfl

def negCircle : RealCircle →+ (Fin 1 → RealCircle) where
  toFun t _ := -t
  map_zero' := funext fun _ => neg_zero
  map_add' a b := funext fun _ => neg_add a b

theorem continuous_negCircle : Continuous negCircle :=
  continuous_pi fun _ => continuous_neg

theorem pull_evenClass_of {X : Type} [TopologicalSpace X] {S : SSet.{0}}
    (g : S ⟶ TopCat.toSSet.obj (TopCat.of X)) (m d : ℕ) (e : d = 2*m)
    (a : rationalCohomology (TopCat.of X) d) :
    simplicialEvenPullback g (evenClass (TopCat.of X) a) =
      DirectSum.of (simplicialEvenCohomology S) m
        (simplicialClassPullback g (2*m) (dualClass X (2*m) (e ▸ a))) := by
  rw [evenClass_of (TopCat.of X) e]
  unfold rationalEvenClass
  rw [simplicialEvenPullback_of]
  rfl

theorem evenClass_eq_of_restrict {X : Type} [TopologicalSpace X] {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : (univ : Set X) ⊆ ⋃ i, U i) (m d : ℕ) (e : d = 2*m)
    (a b : rationalCohomology (TopCat.of X) d)
    (h : simplicialEvenPullback (smallSingularSubcomplex (TopCat.of X) U).ι
        (evenClass (TopCat.of X) a) =
      simplicialEvenPullback (smallSingularSubcomplex (TopCat.of X) U).ι
        (evenClass (TopCat.of X) b)) : a = b := by
  subst e
  rw [pull_evenClass_of _ m _ rfl,pull_evenClass_of _ m _ rfl] at h
  have h' := DirectSum.of_injective
    (β := simplicialEvenCohomology
      (smallSingularSubcomplex (TopCat.of X) U : SSet.{0})) m h
  exact (freeSingularHomologyIso (TopCat.of X) (2*m)).toLinearEquiv.dualMap.injective
    (restrict_injective U hU hc (2*m) h')

variable (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))

theorem bundleClass_complement_line (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] (L : LineData X) :
    bundleClass c (complement L.bundle) =
      1 + PowerSeries.C (evenClass (TopCat.of X) L.c1 ^ 2) * PowerSeries.X := by
  obtain ⟨x0⟩ := ConnectedSpace.toNonempty (α := X)
  have : Nonempty X := ⟨x0⟩
  obtain ⟨r,hp⟩ := exists_columns_connected (complement L.bundle)
  have rank : r+1 = L.n := by
    obtain ⟨B,b,bp⟩ := hp x0
    obtain ⟨C,d,cp⟩ := L.columns x0
    have t1 : (1 - L.proj x0).trace = (r : ℂ) := by
      change ((complement L.bundle).proj x0).trace = _
      rw [← bp,trace_mul_comm,b,trace_one,Fintype.card_fin]
    have t2 : (L.proj x0).trace = 1 := by
      change (L.bundle.proj x0).trace = _
      rw [← cp,trace_mul_comm,d,trace_one,Fintype.card_fin,Nat.cast_one]
    rw [trace_sub,trace_one,Fintype.card_fin,t2] at t1
    change (L.n : ℂ) - 1 = r at t1
    have t3 : (L.n : ℂ) = r+1 := by linear_combination t1
    exact_mod_cast t3.symm
  have le : r+r ≤ L.n+L.n := by omega
  have hq : L.n+L.n = (r+r)+2 := by omega
  rw [bundleClass_eq c (complement L.bundle) hp le]
  set h : C(X, OrientedPlane (L.n+L.n) (r+r)) := bundlePlane (complement L.bundle) hp with hh
  let U : L.K × OrientedPlane (L.n+L.n) (r+r) → Set X := fun k =>
    L.cover.sets k.1 ∩ h ⁻¹' planeCover k.2
  have hf : ∀ k, ∃ w, h '' U k ⊆ planeCover w := fun k =>
    ⟨k.2,image_subset_iff.mpr fun _ hx => hx.2⟩
  let D : L.atlas.OpenCover (L.K × OrientedPlane (L.n+L.n) (r+r)) :=
    { sets := U
      open_sets := fun k => (L.cover.open_sets k.1).inter
        ((isOpen_planeCover k.2).preimage h.continuous)
      cover := fun x _ => by
        obtain ⟨k,hk⟩ := mem_iUnion.mp (L.cover.cover (mem_univ x))
        exact mem_iUnion.mpr ⟨(k,h x),hk,mem_planeCover _⟩
      chart := L.cover.chart
      chart_mem := fun k x hx => inter_subset_left.trans (L.cover.chart_mem k.1 x hx.1) }
  let col : ∀ (m : SimplexCategory) (s : L.atlas.ChartSimplex m) (i : Fin (m.len+1)),
      C(Weight m, Matrix (Fin L.n) (Fin 1) ℂ) := fun m s i =>
    ⟨fun x => L.column (L.sect (s.charts i) ⟨s.baseMap x,s.image_mem i x⟩),
      Continuous.matrix_replicateCol ((L.sect (s.charts i)).continuous.comp
        (s.baseMap.continuous.subtype_mk _))⟩
  have orth : ∀ (m : SimplexCategory) (s : L.atlas.ChartSimplex m) (i : Fin (m.len+1)) x,
      (realFrame (col m s i x))ᵀ * realFrame (col m s i x) = 1 := fun m s i x =>
    realFrame_orthonormal (L.column_orthonormal _ _)
  have left : ∀ (m : SimplexCategory) (s : L.atlas.ChartSimplex m) (i : Fin (m.len+1)) x,
      leftInverse (q := L.n+L.n) (d := 2) (realFrame (col m s i x)) =
        (realFrame (col m s i x))ᵀ := by
    intro m s i x
    unfold leftInverse
    rw [show (realFrame (col m s i x))ᵀ * realFrame (col m s i x) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) from orth m s i x,inv_one,Matrix.one_mul]
  have proj : ∀ (m : SimplexCategory) (s : L.atlas.ChartSimplex m) (i : Fin (m.len+1)) x,
      realFrame (col m s i x) * (realFrame (col m s i x))ᵀ =
        realFrame (L.proj (s.baseMap x)) := by
    intro m s i x
    rw [realFrame_transpose,← realFrame_mul]
    exact congrArg _ (L.column_spans _ _)
  let frameOf : ∀ (m : SimplexCategory), L.atlas.ChartSimplex m →
      FrameSimplex (L.n+L.n) 2 m := fun m s =>
    { frame := fun i => ⟨fun x => realFrame (col m s i x),
        continuous_realFrame (col m s i).continuous⟩
      independent := fun i x => by
        change ((realFrame (col m s i x))ᵀ * realFrame (col m s i x) :
          Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0
        rw [show (realFrame (col m s i x))ᵀ * realFrame (col m s i x) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) from orth m s i x,det_one]
        exact one_ne_zero
      spans := fun i j x => by
        change (realFrame (col m s i x) : Matrix (Fin (L.n+L.n)) (Fin 2) ℝ) *
            leftInverse (q := L.n+L.n) (d := 2) (realFrame (col m s i x)) =
          (realFrame (col m s j x) : Matrix (Fin (L.n+L.n)) (Fin 2) ℝ) *
            leftInverse (q := L.n+L.n) (d := 2) (realFrame (col m s j x))
        rw [left,left]
        exact (proj m s i x).trans (proj m s j x).symm }
  let φ : (D.small : SSet.{0}) ⟶ frameNerve (L.n+L.n) 2 :=
    { app := fun m => TypeCat.ofHom fun s => frameOf m.unop (D.chartSimplex s)
      naturality := fun m m' a => by
        apply ConcreteCategory.hom_ext
        intro s
        have nat := ConcreteCategory.congr_hom (D.chartSection.naturality a) s
        change frameOf _ (D.chartSimplex ((D.small : SSet.{0}).map a s)) =
          FrameSimplex.restrict a.unop (frameOf _ (D.chartSimplex s))
        rw [show D.chartSimplex ((D.small : SSet.{0}).map a s) =
          CircleAtlas.ChartSimplex.restrict a.unop (D.chartSimplex s) from nat]
        apply FrameSimplex.extensionality
        funext i
        rfl }
  have projector : ∀ (m : SimplexCategoryᵒᵖ) (z : (D.small : SSet.{0}).obj m)
      (i : Fin (m.unop.len+1)) (x : Weight m.unop),
      (show FrameSimplex (L.n+L.n) 2 m.unop from φ.app m z).frame i x *
          leftInverse ((show FrameSimplex (L.n+L.n) 2 m.unop from φ.app m z).frame i x) =
        complementMatrix (h ((TopCat.of X).toSSetObjEquiv m z.val x)) := by
    intro m z i x
    change (realFrame (col _ (D.chartSimplex z) i x) : Matrix (Fin (L.n+L.n)) (Fin 2) ℝ) *
        leftInverse (q := L.n+L.n) (d := 2) (realFrame (col _ (D.chartSimplex z) i x)) = _
    rw [left]
    refine (proj _ _ _ _).trans ?_
    have comp : ∀ P : OrientedPlane (L.n+L.n) (r+r),
        complementMatrix P = 1 - planeOperator true P := by
      intro P
      obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
      rw [planeOperator_true]
      rfl
    set y : X := (D.chartSimplex z).baseMap x with hy
    have op : planeOperator true (h y) =
        (realFrame (1 - L.proj y : Matrix (Fin L.n) (Fin L.n) ℂ) :
          Matrix (Fin (L.n+L.n)) (Fin (L.n+L.n)) ℝ) :=
      operator_bundlePlane (complement L.bundle) hp y
    have sum : realFrame (L.proj y) + (realFrame (1 - L.proj y : Matrix (Fin L.n) (Fin L.n) ℂ) :
          Matrix (Fin (L.n+L.n)) (Fin (L.n+L.n)) ℝ) =
        (1 : Matrix (Fin (L.n+L.n)) (Fin (L.n+L.n)) ℝ) := by
      rw [← realFrame_add,add_sub_cancel]
      exact realFrame_one
    exact (eq_sub_of_add_eq sum).trans ((comp (h y)).trans (congrArg (1 - ·) op)).symm
  let v : (D.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle := D.classifying
  let τ : (D.small : SSet.{0}) ⟶ torusClassifyingSimplicialSet 1 :=
    v ≫ additiveBarMap negCircle continuous_negCircle
  have cocycle : ∀ (m : SimplexCategory) (z : (D.small : SSet.{0}).obj (op m)),
      (show FrameSimplex (L.n+L.n) 2 m from φ.app (op m) z).cocycle =
        linearMatrices (n := m) ((monoidClassifyingMap (specialToLinear 2)).app (op m)
          ((torusSpecialClassifying 1 2 le_rfl).app (op m) (τ.app (op m) z))) := by
    intro m z
    set s := D.chartSimplex z with hs
    funext i j
    apply ContinuousMap.ext
    intro x
    change leftInverse (q := L.n+L.n) (d := 2) (realFrame (col m s j x)) *
        (realFrame (col m s i x) : Matrix (Fin (L.n+L.n)) (Fin 2) ℝ) = _
    rw [left]
    set M := (monoidClassifyingMap (specialToLinear 2)).app (op m)
      ((torusSpecialClassifying 1 2 le_rfl).app (op m) (τ.app (op m) z)) with hM
    set a := linearArrow M i x with ha
    set b := linearArrow M j x with hb
    change _ = (b * a⁻¹).val
    let w : Fin (m.len+1) → RealCircle := fun k => s.transitionFamily 0 k x
    have value : ∀ k : Fin (m.len+1), (linearArrow M k x).val =
        (specialInclude (le_refl (2*1)) (specialRealification 1
          (torusUnitaryDiagonal 1 fun _ => -w k))).val.val := by
      intro k
      have zero : w 0 = 0 := congrArg (fun f => f x) (s.transitionFamily_self 0)
      have e : (fun _ : Fin 1 => -w k) - (fun _ : Fin 1 => -w 0) = fun _ => -w k := by
        funext t
        rw [Pi.sub_apply,zero,neg_zero,sub_zero]
      rw [← e]
      rfl
    have va : a.val = realFrame (Matrix.of fun _ _ : Fin 1 =>
        (realCircleHomeomorph (-w i) : ℂ)) := by
      rw [ha,value,torusMatrix]
    have vb : b.val = realFrame (Matrix.of fun _ _ : Fin 1 =>
        (realCircleHomeomorph (-w j) : ℂ)) := by
      rw [hb,value,torusMatrix]
    set θ : RealCircle := L.atlas.transition (s.charts j) (s.charts i)
      ⟨s.baseMap x,s.image_mem j x,s.image_mem i x⟩ with hθ
    have split : w i = θ + w j := by
      exact congrArg (fun f => f x) (s.transitionFamily_trans 0 j i)
    have inner : (col m s j x)ᴴ * col m s i x =
        Matrix.of fun _ _ : Fin 1 => (realCircleHomeomorph θ : ℂ) := by
      refine Matrix.ext fun p q => ?_
      have t := L.transition (s.charts j) (s.charts i) (s.baseMap x) (s.image_mem j x)
        (s.image_mem i x)
      have u := L.unit (s.charts j) ⟨s.baseMap x,s.image_mem j x⟩
      change star (L.sect (s.charts j) ⟨s.baseMap x,s.image_mem j x⟩) ⬝ᵥ
        L.sect (s.charts i) ⟨s.baseMap x,s.image_mem i x⟩ = _
      rw [t,dotProduct_smul,u,smul_eq_mul,mul_one]
      rfl
    have product : (realFrame (col m s j x))ᵀ * realFrame (col m s i x) * a.val = b.val := by
      rw [va,vb,realFrame_transpose,← realFrame_mul,← realFrame_mul,inner]
      refine congrArg _ (Matrix.ext fun p q => ?_)
      rw [mul_apply,Fin.sum_univ_one]
      change (realCircleHomeomorph θ : ℂ) * (realCircleHomeomorph (-w i) : ℂ) =
        (realCircleHomeomorph (-w j) : ℂ)
      rw [← Circle.coe_mul,← realCircleHomeomorph_add]
      refine congrArg (fun t => (realCircleHomeomorph t : ℂ)) ?_
      rw [split]
      abel
    rw [Units.val_mul]
    refine Eq.trans ?_ (congrArg (fun y => y * (a⁻¹).val) product)
    change _ = (realFrame (col m s j x))ᵀ * realFrame (col m s i x) * a.val * a⁻¹.val
    rw [Matrix.mul_assoc _ a.val]
    change _ = _ * (a.val * a⁻¹.val)
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
    exact (Matrix.mul_one _).symm
  have pulled : ∀ j : ℕ,
      simplicialClassPullback D.small.ι (4*(j+1))
          (dualClass X (4*(j+1)) (planeClass c le h j)) =
        simplicialClassPullback τ (4*(j+1))
          (simplicialClassPullback (torusSpecialClassifying 1 2 le_rfl) (4*(j+1))
            (universalClass (c j) 2)) := by
    intro j
    rw [← planeTangentClass_eq_planeClass c hq]
    have a := frames_class hq h U hf φ projector (c j)
    refine a.trans ?_
    unfold universalClass
    rw [simplicialClassPullback_comp,simplicialClassPullback_comp]
    have e : simplicialClassPullback φ (4*(j+1))
          (simplicialFreeCohomologyClass (frameCochain (c j))) =
        simplicialClassPullback
          ((τ ≫ torusSpecialClassifying 1 2 le_rfl) ≫ monoidClassifyingMap (specialToLinear 2))
          (4*(j+1)) (simplicialFreeCohomologyClass (linearCocycle (c j) 2)) := by
      refine (simplicialClassPullback_classes φ _ (frameCochain_closed (hc j))).trans
        (Eq.trans ?_ (simplicialClassPullback_classes _ _ (linearCocycle_closed (hc j) 2)).symm)
      refine congrArg simplicialFreeCohomologyClass (funext fun z => ?_)
      exact congrArg (c j 2) (cocycle ⦋4*(j+1)⦌ z)
    exact e
  have roots : ∀ j : ℕ,
      simplicialEvenPullback D.small.ι (evenClass (TopCat.of X) (planeClass c le h j)) =
        simplicialEvenPullback τ (torusEvenRoots 1 (j+1)) := by
    intro j
    rw [← pontryaginTotal_torus c hc hn 1 2 le_rfl (j+1),
      pull_evenClass_of _ (2*(j+1)) _ (by omega)]
    change _ = simplicialEvenPullback τ (simplicialEvenPullback
      (torusSpecialClassifying 1 2 le_rfl) (DirectSum.of
        (simplicialEvenCohomology (monoidClassifying (specialMatrices 2))) (2*(j+1))
        (universalEvenClass j (c j) 2)))
    rw [simplicialEvenPullback_of,simplicialEvenPullback_of]
    refine congrArg _ ?_
    have key : ∀ (m : ℕ) (e : 4*(j+1) = m) (A : rationalCohomology (TopCat.of X) (4*(j+1)))
        (B : simplicialFreeCohomology (monoidClassifying (specialMatrices 2)) (4*(j+1))),
        simplicialClassPullback D.small.ι (4*(j+1)) (dualClass X (4*(j+1)) A) =
          simplicialClassPullback τ (4*(j+1))
            (simplicialClassPullback (torusSpecialClassifying 1 2 le_rfl) (4*(j+1)) B) →
        simplicialClassPullback D.small.ι m (dualClass X m (e ▸ A)) =
          simplicialClassPullback τ m
            (simplicialClassPullback (torusSpecialClassifying 1 2 le_rfl) m (e ▸ B)) := by
      rintro m rfl A B t
      exact t
    exact key _ (by omega) _ _ (pulled j)
  have firstRoot : simplicialEvenPullback τ (torusChernRingRoot 1 0) =
      -simplicialEvenPullback D.small.ι (evenClass (TopCat.of X) L.c1) := by
    have neg : barClass (τ ≫ torusBarProjection 1 0) = -barClass v := by
      set w : (D.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle :=
        τ ≫ torusBarProjection 1 0 with hw
      have zero : barClass (barAdd v w) = 0 := by
        refine barClass_zero _ ?_
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro z
        refine AdditiveBarSimplex.extensionality _ _ (funext fun k => ?_)
        have key : ∀ a : C(SimplexWeight m.unop, RealCircle), (a + -a) + (a + -a) = a + -a :=
          fun a => by rw [add_neg_cancel,add_zero]
        exact key _
      rw [barClass_add] at zero
      exact eq_neg_of_add_eq_zero_right zero
    have l : L.c1 = D.firstChern := CircleAtlas.OpenCover.firstChern_independent _ _
    unfold torusChernRingRoot circleChernRingClass
    rw [pull_evenClass_of _ 1 2 rfl,simplicialEvenPullback_of,simplicialEvenPullback_of,← map_neg]
    refine congrArg _ ?_
    change simplicialClassPullback τ 2 (simplicialClassPullback (torusBarProjection 1 0) 2
        (simplicialFreeCohomologyClass firstChernCochain)) =
      -simplicialClassPullback D.small.ι 2 (dualClass X 2 L.c1)
    rw [simplicialClassPullback_comp,l,cover_dualClass]
    exact neg
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    refine (coeff_total_zero c le h).trans ?_
    rw [map_add,PowerSeries.coeff_one,ite_eq_left rfl,PowerSeries.coeff_zero_mul_X,add_zero]
  | succ j =>
    refine (coeff_total_succ c le h j).trans ?_
    rw [map_add,PowerSeries.coeff_one,ite_eq_right (by omega),zero_add,
      PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_C]
    cases j with
    | zero =>
      rw [ite_eq_left rfl,sq,← evenClass_cup (TopCat.of X) (show 2+2 = 4 from rfl) even_two even_two]
      refine congrArg _ (evenClass_eq_of_restrict U D.open_sets D.cover 2 4 rfl _ _ ?_)
      refine (roots 0).trans ?_
      have e : torusEvenRoots 1 1 = torusChernRingRoot 1 0 ^ 2 := by
        unfold torusEvenRoots
        have s : squareElementary 1 1 = (MvPolynomial.X 0)^2 := by
          unfold squareElementary
          rw [show (Finset.univ : Finset (Fin 1)).powersetCard 1 = {{0}} from rfl,
            Finset.sum_singleton,Finset.prod_singleton]
        rw [s,map_pow]
        unfold torusRootHom
        rw [MvPolynomial.eval₂Hom_X']
      have square : ∀ a : simplicialEvenCohomologyRing (D.small : SSet.{0}),
          (-a) * (-a) = a * a := by
        intro a
        have left : (-a) * (-a) + a * (-a) = 0 := by
          rw [← add_mul,neg_add_cancel,zero_mul]
        have right : a * a + a * (-a) = 0 := by
          rw [← mul_add,add_neg_cancel,mul_zero]
        exact add_right_cancel (left.trans right.symm)
      rw [e,map_pow,firstRoot,sq,square,← map_mul,
        ← evenClass_cup (TopCat.of X) (show 2+2 = 4 from rfl) even_two even_two]
      rfl
    | succ j =>
      rw [ite_eq_right (by omega)]
      have zero : evenClass (TopCat.of X) (planeClass c le h (j+1)) =
          evenClass (TopCat.of X) (0 : rationalCohomology (TopCat.of X) (4*(j+1+1))) := by
        refine congrArg _ (evenClass_eq_of_restrict U D.open_sets D.cover (2*(j+1+1)) _
          (by omega) _ _ ?_)
        refine (roots (j+1)).trans ?_
        have e : torusEvenRoots 1 (j+1+1) = 0 := by
          unfold torusEvenRoots
          have s : squareElementary 1 (j+1+1) = 0 := by
            unfold squareElementary
            rw [Finset.powersetCard_eq_empty.mpr (by
              rw [Finset.card_univ,Fintype.card_fin]
              omega),Finset.sum_empty]
          rw [s,map_zero]
        rw [e,map_zero,pull_evenClass_of _ (2*(j+1+1)) _ (by omega)]
        have z : ∀ (m : ℕ) (t : 4*(j+1+1) = m),
            (t ▸ (0 : rationalCohomology (TopCat.of X) (4*(j+1+1)))) =
              (0 : rationalCohomology (TopCat.of X) m) := by
          rintro m rfl
          rfl
        rw [z,map_zero,classPullback_zero,map_zero]
        rfl
      rw [zero,evenClass_of (TopCat.of X) (n := 2*(j+1+1)) (by omega)]
      have z : ∀ (m : ℕ) (t : 4*(j+1+1) = m),
          (t ▸ (0 : rationalCohomology (TopCat.of X) (4*(j+1+1)))) =
            (0 : rationalCohomology (TopCat.of X) m) := by
        rintro m rfl
        rfl
      rw [z]
      unfold rationalEvenClass
      rw [map_zero,map_zero]

theorem bundleClass_line (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] (L : LineData X) :
    bundleClass c L.bundle *
      (1 + PowerSeries.C (evenClass (TopCat.of X) L.c1 ^ 2) * PowerSeries.X) = 1 := by
  rw [← bundleClass_complement_line c hc hn,← bundleClass_add c hc hn,
    bundleClass_equivalent c hc hn (equivalent_add_complement L.bundle)]
  exact bundleClass_const c _ (1 : Matrix (Fin L.bundle.n) (Fin L.bundle.n) ℂ) fun _ => rfl

end Novikov.Serre
