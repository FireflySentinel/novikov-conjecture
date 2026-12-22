module

public import Mathlib
public import OAI.Topology.HomotopyGroup.HomotopyExtension

@[expose] public section

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace Novikov.Serre.Duffy

universe u

abbrev Std (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

abbrev Simplex (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

def Boundary (n : ℕ) : Set (Std n) := {s | ∃ i, s.weights i = 0}

def SphereMap (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  {f : C(Std n,X) // ∀ s ∈ Boundary n, f s = x}

instance (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : FunLike (SphereMap n X x) (Std n) X where
  coe f := f.1
  coe_injective := fun _ _ h => Subtype.ext (ContinuousMap.ext (congrFun h))

@[ext] theorem SphereMap.ext {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X}
    {f g : SphereMap n X x} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext _ _ h

instance (n : ℕ) : T2Space (Std n) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space

def face {n : ℕ} (i : Fin (n+2)) : C(Simplex n, Simplex (n+1)) :=
  ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ _⟩

lemma face_zero {n : ℕ} (i : Fin (n+2)) (s : Simplex n) : (face i s).weights i = 0 := by
  exact Finsupp.mapDomain_of_notMem_range s.weights i (by simp)

lemma face_succAbove {n : ℕ} (i : Fin (n+2)) (s : Simplex n) (j : Fin (n+1)) :
    (face i s).weights (i.succAbove j) = s.weights j := by
  exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective s.weights j

def drop {n : ℕ} (i : Fin (n+2)) (s : Simplex (n+1)) (hi : s.weights i = 0) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm (fun j => s.weights (i.succAbove j))
  nonneg := by
    intro j
    exact s.weights_nonneg _
  total := by
    have hs := s.total_of_fintype
    rw [Fin.sum_univ_succAbove _ i, hi,zero_add] at hs
    simpa [Finsupp.sum_fintype] using hs


lemma face_drop {n : ℕ} (i : Fin (n+2)) (s : Simplex (n+1)) (hi : s.weights i = 0) :
    face i (drop i s hi) = s := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k,h⟩
  · subst j
    exact (face_zero _ _).trans hi.symm
  · subst j
    exact face_succAbove i _ k

def cone {n : ℕ} (t : I) (s : Std n) : Std (n+1) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (t:ℝ) (fun i => (1-t:ℝ)*s.weights i))
  nonneg := by
    intro i
    induction i using Fin.cases with
    | zero => exact t.2.1
    | succ i => exact mul_nonneg (sub_nonneg.mpr t.2.2) (s.weights_nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i : Fin (n+2), Fin.cons (t:ℝ) (fun i => (1-t:ℝ)*s.weights i) i = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,s.total_of_fintype,mul_one]
    ring

@[simp] lemma cone_zero {n : ℕ} (t : I) (s : Std n) : (cone t s).weights 0 = t := rfl
@[simp] lemma cone_succ {n : ℕ} (t : I) (s : Std n) (i : Fin (n+1)) :
    (cone t s).weights i.succ = (1-t:ℝ)*s.weights i := rfl

lemma continuous_cone (n : ℕ) : Continuous (fun z : I × Std n => cone z.1 z.2) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+2))).continuous_iff.mpr
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => exact continuous_subtype_val.comp continuous_fst
  | succ i =>
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)

def toSimplex : ∀ n, C((Fin n → I),Std n)
  | 0 => ContinuousMap.const _ (Convexity.StdSimplex.single (0 : Fin 1))
  | n+1 => ⟨fun t => cone (t 0) (toSimplex n (fun i => t i.succ)),
      by
        have h : Continuous (fun t : Fin (n+1) → I =>
            (t 0,toSimplex n (fun i => t i.succ))) :=
          (continuous_apply 0).prodMk ((toSimplex n).continuous.comp
            (continuous_pi (fun i => continuous_apply i.succ)))
        exact (continuous_cone n).comp h⟩

@[simp] lemma toSimplex_succ_zero (n : ℕ) (t : Fin (n+1) → I) :
    (toSimplex (n+1) t).weights 0 = t 0 := rfl
@[simp] lemma toSimplex_succ_succ (n : ℕ) (t : Fin (n+1) → I) (i : Fin (n+1)) :
    (toSimplex (n+1) t).weights i.succ =
      (1-t 0:ℝ)*(toSimplex n (fun j => t j.succ)).weights i := rfl

lemma simplex_coordinate_le_one {n : ℕ} (s : Std n) (i : Fin (n+1)) : s.weights i ≤ 1 := by
  have h := Finset.single_le_sum (fun j _ => s.weights_nonneg j) (Finset.mem_univ i)
  rwa [s.total_of_fintype] at h

lemma tail_sum {n : ℕ} (s : Std (n+1)) : ∑ i : Fin (n+1), s.weights i.succ = 1-s.weights 0 := by
  have h := s.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  linarith

def tail {n : ℕ} (s : Std (n+1)) (h : s.weights 0 ≠ 1) : Std n where
  weights := Finsupp.equivFunOnFinite.symm (fun i => s.weights i.succ/(1-s.weights 0))
  nonneg := by
    intro i
    exact div_nonneg (s.weights_nonneg _) (sub_nonneg.mpr (simplex_coordinate_le_one s 0))
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i : Fin (n+1), s.weights i.succ/(1-s.weights 0) = 1
    rw [← Finset.sum_div,tail_sum,div_self (sub_ne_zero.mpr (Ne.symm h))]

lemma cone_tail {n : ℕ} (s : Std (n+1)) (h : s.weights 0 ≠ 1) :
    cone ⟨s.weights 0,s.weights_nonneg 0,simplex_coordinate_le_one s 0⟩ (tail s h) = s := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (1-s.weights 0)*(s.weights i.succ/(1-s.weights 0)) = s.weights i.succ
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

lemma coordinate_zero_of_head_one {n : ℕ} (s : Std (n+1)) (h : s.weights 0 = 1)
    (i : Fin (n+1)) : s.weights i.succ = 0 := by
  have ht := tail_sum s
  rw [h,sub_self] at ht
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => s.weights_nonneg j.succ)).mp ht i (Finset.mem_univ i)

lemma cone_one {n : ℕ} (s : Std (n+1)) (h : s.weights 0 = 1) (v : Std n) :
    cone 1 v = s := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  induction i using Fin.cases with
  | zero => exact h.symm
  | succ i => simp [coordinate_zero_of_head_one s h i]

lemma surjective (n : ℕ) : Function.Surjective (toSimplex n) := by
  induction n with
  | zero =>
    intro s
    exact ⟨Fin.elim0,Subsingleton.elim _ _⟩
  | succ n ih =>
    intro s
    by_cases h : s.weights 0 = 1
    · refine ⟨Fin.cons 1 (fun _ => 0),?_⟩
      exact cone_one s h _
    · obtain ⟨v,hv⟩ := ih (tail s h)
      refine ⟨Fin.cons ⟨s.weights 0,s.weights_nonneg _,simplex_coordinate_le_one s 0⟩ v,?_⟩
      change cone _ (toSimplex n v) = s
      rw [hv]
      exact cone_tail s h

lemma isQuotientMap (n : ℕ) : IsQuotientMap (toSimplex n) :=
  IsQuotientMap.of_surjective_continuous (surjective n) (toSimplex n).continuous

lemma boundary_iff : ∀ n (t : Fin n → I),
    (∃ i, (toSimplex n t).weights i = 0) ↔ t ∈ Cube.boundary (Fin n)
  | 0, t => by simp [toSimplex,Cube.boundary]
  | n+1, t => by
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.cases with
      | zero => exact ⟨0,Or.inl (Subtype.ext hi)⟩
      | succ i =>
        rw [toSimplex_succ_succ,mul_eq_zero] at hi
        rcases hi with h | h
        · exact ⟨0,Or.inr (Subtype.ext (sub_eq_zero.mp h).symm)⟩
        · obtain ⟨j,hj⟩ := (boundary_iff n (fun j => t j.succ)).mp ⟨i,h⟩
          exact ⟨j.succ,hj⟩
    · rintro ⟨i,hi⟩
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h
        · exact ⟨0,by simp [h]⟩
        · refine ⟨(0 : Fin (n+1)).succ,?_⟩
          rw [toSimplex_succ_succ,h]
          simp
      | succ i =>
        obtain ⟨j,hj⟩ := (boundary_iff n (fun j => t j.succ)).mpr ⟨i,hi⟩
        exact ⟨j.succ,by simp [hj]⟩

lemma injective_off_boundary : ∀ n {v w : Fin n → I},
    toSimplex n v = toSimplex n w → v ∉ Cube.boundary (Fin n) → v = w
  | 0, v, w, h, hv => Subsingleton.elim _ _
  | n+1, v, w, h, hv => by
    have h₀ : v 0 = w 0 := Subtype.ext (congrArg (fun s : Std (n+1) => s.weights 0) h)
    have hneq : (1-v 0:ℝ) ≠ 0 := by
      intro hz
      apply hv
      exact ⟨0,Or.inr (Subtype.ext (sub_eq_zero.mp hz).symm)⟩
    have htail : toSimplex n (fun i => v i.succ) = toSimplex n (fun i => w i.succ) := by
      apply Convexity.StdSimplex.ext
      apply Finsupp.ext
      intro i
      have hi := congrArg (fun s : Std (n+1) => s.weights i.succ) h
      simp only [toSimplex_succ_succ,← h₀] at hi
      exact mul_left_cancel₀ hneq hi
    have hv' : (fun i => v i.succ) ∉ Cube.boundary (Fin n) := by
      rintro ⟨i,hi⟩
      exact hv ⟨i.succ,hi⟩
    have hh := injective_off_boundary n htail hv'
    funext i
    induction i using Fin.cases with
    | zero => exact h₀
    | succ i => exact congrFun hh i


section

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {x : X}

def loop (f : SphereMap n X x) : GenLoop (Fin n) X x :=
  ⟨f.1.comp (toSimplex n),fun v hv => f.2 _ ((boundary_iff n v).mpr hv)⟩

lemma loop_fiber (p : GenLoop (Fin n) X x) {v w : Fin n → I}
    (h : toSimplex n v = toSimplex n w) : p v = p w := by
  by_cases hv : v ∈ Cube.boundary (Fin n)
  · have hw : w ∈ Cube.boundary (Fin n) :=
      (boundary_iff n w).mp (h ▸ (boundary_iff n v).mpr hv)
    exact (p.2 v hv).trans (p.2 w hw).symm
  · exact congrArg p (injective_off_boundary n h hv)

def ofLoop (p : GenLoop (Fin n) X x) : SphereMap n X x :=
  ⟨(isQuotientMap n).lift p.1 (fun _ _ h => loop_fiber p h),by
    intro s hs
    obtain ⟨t,rfl⟩ := surjective n s
    have he := DFunLike.congr_fun ((isQuotientMap n).lift_comp p.1
      (fun _ _ h => loop_fiber p h)) t
    exact he.trans (p.2 t ((boundary_iff n t).mp hs))⟩

@[simp] theorem ofLoop_apply (p : GenLoop (Fin n) X x) (v : Fin n → I) :
    ofLoop p (toSimplex n v) = p v :=
  DFunLike.congr_fun ((isQuotientMap n).lift_comp p.1 (fun _ _ h => loop_fiber p h)) v

@[simp] theorem loop_ofLoop (p : GenLoop (Fin n) X x) : loop (ofLoop p) = p := by
  ext v
  exact ofLoop_apply p v

@[simp] theorem ofLoop_loop (f : SphereMap n X x) : ofLoop (loop f) = f := by
  ext s
  obtain ⟨v,rfl⟩ := surjective n s
  exact ofLoop_apply (loop f) v

def homotopy {f g : SphereMap n X x}
    (H : f.1.HomotopyRel g.1 (Boundary n)) :
    (loop f).1.HomotopyRel (loop g).1 (Cube.boundary (Fin n)) where
  toHomotopy :=
  { toFun := fun z => H (z.1,toSimplex n z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk ((toSimplex n).continuous.comp continuous_snd))
    map_zero_left := fun v => H.apply_zero (toSimplex n v)
    map_one_left := fun v => H.apply_one (toSimplex n v) }
  prop' := fun t v hv => H.eq_fst t ((boundary_iff n v).mpr hv)

def cylinder (n : ℕ) : C(I × (Fin n → I), I × Std n) :=
  ⟨fun z => (z.1,toSimplex n z.2),
    continuous_fst.prodMk ((toSimplex n).continuous.comp continuous_snd)⟩

lemma cylinder_quotient (n : ℕ) : IsQuotientMap (cylinder n) :=
  IsQuotientMap.of_surjective_continuous (by
    rintro ⟨t,s⟩
    obtain ⟨v,rfl⟩ := surjective n s
    exact ⟨(t,v),rfl⟩) (cylinder n).continuous

lemma homotopy_fiber {f g : SphereMap n X x}
    (H : (loop f).1.HomotopyRel (loop g).1 (Cube.boundary (Fin n)))
    (v w : I × (Fin n → I)) (h : cylinder n v = cylinder n w) : H v = H w := by
  have ht : v.1 = w.1 := congrArg (fun z : I × Std n => z.1) h
  have hvw : toSimplex n v.2 = toSimplex n w.2 := congrArg Prod.snd h
  by_cases hv : v.2 ∈ Cube.boundary (Fin n)
  · have hw := (boundary_iff n w.2).mp (hvw ▸ (boundary_iff n v.2).mpr hv)
    exact (H.eq_fst _ hv).trans ((loop_fiber (loop f) hvw).trans (H.eq_fst _ hw).symm)
  · exact congrArg H (Prod.ext ht (injective_off_boundary n hvw hv))

def homotopyOfLoop {f g : SphereMap n X x}
    (H : (loop f).1.HomotopyRel (loop g).1 (Cube.boundary (Fin n))) :
    f.1.HomotopyRel g.1 (Boundary n) := by
  let K : C(I × Std n,X) := (cylinder_quotient n).lift H.toContinuousMap (homotopy_fiber H)
  have hK (t : I) (v : Fin n → I) : K (t,toSimplex n v) = H (t,v) :=
    DFunLike.congr_fun ((cylinder_quotient n).lift_comp H.toContinuousMap (homotopy_fiber H)) (t,v)
  refine
  { toHomotopy :=
    { toContinuousMap := K
      map_zero_left := ?_
      map_one_left := ?_ }
    prop' := ?_ }
  · intro s
    obtain ⟨v,rfl⟩ := surjective n s
    exact (hK 0 v).trans (H.apply_zero v)
  · intro s
    obtain ⟨v,rfl⟩ := surjective n s
    exact (hK 1 v).trans (H.apply_one v)
  · intro t s hs
    obtain ⟨v,rfl⟩ := surjective n s
    exact (hK t v).trans (H.eq_fst t ((boundary_iff n v).mp hs))

def homotopyClass (f : SphereMap n X x) : HomotopyGroup.Pi n X x :=
  Quotient.mk _ (loop f)

lemma class_eq_iff (f g : SphereMap n X x) :
    homotopyClass f = homotopyClass g ↔ Nonempty (f.1.HomotopyRel g.1 (Boundary n)) := by
  constructor
  · intro h
    obtain ⟨H⟩ := Quotient.exact h
    exact ⟨homotopyOfLoop H⟩
  · rintro ⟨H⟩
    exact Quotient.sound ⟨homotopy H⟩


end

namespace DuffyTriangle

lemma cone_face {n : ℕ} (t : I) (i : Fin (n+2)) (s : Std n) :
    cone t (face i s) = face i.succ (cone t s) := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro coordinate
  rcases Fin.eq_self_or_eq_succAbove i.succ coordinate with rfl | ⟨k,rfl⟩
  · rw [cone_succ,face_zero,face_zero,mul_zero]
  · rw [face_succAbove]
    induction k using Fin.cases with
    | zero => rw [Fin.succ_succAbove_zero,cone_zero,cone_zero]
    | succ k => rw [Fin.succ_succAbove_succ,cone_succ,face_succAbove,cone_succ]

def edge : ∀ n, C((Fin n → I) × Std 1,Std (n+1))
  | 0 => ⟨Prod.snd,continuous_snd⟩
  | n+1 => ⟨fun z => cone (z.1 0) (edge n ((fun i => z.1 i.succ),z.2)),by
      have h : Continuous (fun z : (Fin (n+1) → I) × Std 1 =>
          (z.1 0,edge n ((fun i => z.1 i.succ),z.2))) :=
        ((continuous_apply 0).comp continuous_fst).prodMk
          ((edge n).continuous.comp ((continuous_pi (fun i =>
            (continuous_apply i.succ).comp continuous_fst)).prodMk continuous_snd))
      exact (continuous_cone (n+1)).comp h⟩

def triangle : ∀ n, C((Fin n → I) × Std 2,Std (n+2))
  | 0 => ⟨Prod.snd,continuous_snd⟩
  | n+1 => ⟨fun z => cone (z.1 0) (triangle n ((fun i => z.1 i.succ),z.2)),by
      have h : Continuous (fun z : (Fin (n+1) → I) × Std 2 =>
          (z.1 0,triangle n ((fun i => z.1 i.succ),z.2))) :=
        ((continuous_apply 0).comp continuous_fst).prodMk
          ((triangle n).continuous.comp ((continuous_pi (fun i =>
            (continuous_apply i.succ).comp continuous_fst)).prodMk continuous_snd))
      exact (continuous_cone (n+2)).comp h⟩

def lastFace : ∀ n, Fin 3 → Fin (n+3)
  | 0,i => i
  | n+1,i => (lastFace n i).succ

lemma lastFace_val : ∀ n (i : Fin 3), (lastFace n i).val = n+i.val
  | 0,i => by simp [lastFace]
  | n+1,i => by simp only [lastFace,Fin.val_succ,lastFace_val]; omega

lemma triangle_face : ∀ n (t : Fin n → I) (i : Fin 3) (s : Std 1),
    triangle n (t,face i s) = face (lastFace n i) (edge n (t,s))
  | 0,t,i,s => rfl
  | n+1,t,i,s => by
    change cone (t 0) (triangle n ((fun j => t j.succ),face i s)) =
      face (lastFace n i).succ (cone (t 0) (edge n ((fun j => t j.succ),s)))
    rw [triangle_face,cone_face]

lemma edge_cube : ∀ n (t : Fin n → I) (a : I),
    edge n (t,toSimplex 1 (fun _ => a)) = toSimplex (n+1) (Fin.snoc t a)
  | 0,t,a => rfl
  | n+1,t,a => by
    change cone (t 0) (edge n ((fun i => t i.succ),toSimplex 1 (fun _ => a))) =
      cone ((Fin.snoc t a : Fin (n+2) → I) 0) (toSimplex (n+1) (fun i => (Fin.snoc t a : Fin (n+2) → I) i.succ))
    rw [edge_cube,Fin.snoc_apply_zero]
    congr 2
    have ht : t = Fin.cons (t 0) (fun i => t i.succ) := (Fin.cons_self_tail t).symm
    rw [ht,← Fin.cons_snoc_eq_snoc_cons]
    rfl

def DoubleBoundary (n : ℕ) : Set (Std n) := {s | ∃ i j, i ≠ j ∧ s.1 i = 0 ∧ s.1 j = 0}

lemma doubleBoundary_cone {n : ℕ} (t : I) (s : Std n) (hs : s ∈ DoubleBoundary n) :
    cone t s ∈ DoubleBoundary (n+1) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hs
  exact ⟨i.succ,j.succ,fun h => hij (Fin.succ_inj.mp h),by simp [hi],by simp [hj]⟩

lemma doubleBoundary_cone_one {n : ℕ} (s : Std (n+1)) : cone 1 s ∈ DoubleBoundary (n+2) := by
  refine ⟨(0 : Fin (n+2)).succ,(1 : Fin (n+2)).succ,?_,?_,?_⟩
  · intro h
    have hh := Fin.succ_inj.mp h
    have hh' := congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_one] at hh'
    omega
  · rw [cone_succ]; simp
  · rw [cone_succ]; simp

variable {X : Type u} [TopologicalSpace X] {x : X}

lemma triangle_boundary : ∀ n (F : C(Std (n+2),X))
    (_ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (_ : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x)
    (t : Fin n → I), t ∈ Cube.boundary (Fin n) → ∀ s, F (triangle n (t,s)) = x
  | 0,F,h₂,he,t,ht,s => by obtain ⟨i,_⟩ := ht; exact Fin.elim0 i
  | n+1,F,h₂,he,t,ht,s => by
    obtain ⟨i,hi⟩ := ht
    induction i using Fin.cases with
    | zero =>
      rcases hi with hi | hi
      · change F (cone (t 0) (triangle n ((fun j => t j.succ),s))) = x
        have hz : (cone (t 0) (triangle n ((fun j => t j.succ),s))).1 0 = 0 := by simp [hi]
        rw [← face_drop 0 _ hz]
        exact DFunLike.congr_fun (he 0 (by simp)) _
      · change F (cone (t 0) (triangle n ((fun j => t j.succ),s))) = x
        rw [hi]
        exact h₂ _ (doubleBoundary_cone_one _)
    | succ i =>
      let G : C(Std (n+2),X) := F.comp ⟨fun s => cone (t 0) s,
        (continuous_cone (n+2)).comp (continuous_const.prodMk continuous_id)⟩
      apply triangle_boundary n G
      · intro v hv
        exact h₂ _ (doubleBoundary_cone (t 0) v hv)
      · intro j hj
        ext a
        change F (cone (t 0) (face j a)) = x
        rw [cone_face]
        exact DFunLike.congr_fun (he j.succ (by simpa only [Fin.val_succ] using Nat.succ_lt_succ hj)) _
      · exact ⟨i,hi⟩

def looped (n : ℕ) (F : C(Std (n+2),X))
    (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (he : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x) :
    C(Std 2,GenLoop (Fin n) X x) :=
  let K : C(Std 2 × (Fin n → I),X) := (F.comp (triangle n)).comp ⟨Prod.swap,continuous_swap⟩
  ⟨fun s => ⟨K.curry s,fun t ht => triangle_boundary n F h₂ he t ht s⟩,
    K.curry.continuous.subtype_mk _⟩

@[simp] lemma looped_apply (n : ℕ) (F : C(Std (n+2),X))
    (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (he : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x)
    (s : Std 2) (t : Fin n → I) : looped n F h₂ he s t = F (triangle n (t,s)) := rfl

end DuffyTriangle

def coordinates (n : ℕ) : Std n ≃ₜ OAI.Topology.SingularHomology.Simplex n :=
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun s => ⟨s.weights,fun i => s.weights_nonneg i,s.total_of_fintype⟩
        invFun := fun p =>
          { weights := Finsupp.equivFunOnFinite.symm p.1
            nonneg := fun i => p.2.1 i
            total := by
              rw [Finsupp.sum_fintype _ _ (by simp)]
              exact p.2.2 }
        left_inv := fun s => by
          apply Convexity.StdSimplex.ext
          exact Finsupp.equivFunOnFinite.symm_apply_apply _
        right_inv := fun p => Subtype.ext rfl })
    ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous.subtype_mk _)

theorem contractibleSpace_std (n : ℕ) : ContractibleSpace (Std n) := by
  have : ContractibleSpace (OAI.Topology.SingularHomology.Simplex n) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨coordinates n (Convexity.StdSimplex.single 0),(coordinates n (Convexity.StdSimplex.single 0)).2⟩
  exact (coordinates n).contractibleSpace

namespace TrianglePath

lemma duffy_one_zero : toSimplex 1 (fun _ => (0 : I)) = Convexity.StdSimplex.single 1 := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro coordinate
  fin_cases coordinate <;> norm_num [toSimplex,cone,Finsupp.single_apply]

lemma duffy_one_one : toSimplex 1 (fun _ => (1 : I)) = Convexity.StdSimplex.single 0 := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro coordinate
  fin_cases coordinate <;> norm_num [toSimplex,cone,Finsupp.single_apply]

lemma face_vertex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    face i (Convexity.StdSimplex.single j) = Convexity.StdSimplex.single (i.succAbove j) :=
  Convexity.StdSimplex.map_single _ _

def edgePath (i : Fin 3) :
    Path (Convexity.StdSimplex.single (i.succAbove 1) : Std 2)
      (Convexity.StdSimplex.single (i.succAbove 0)) where
  toFun a := face i (toSimplex 1 (fun _ => a))
  continuous_toFun := (face i).continuous.comp ((toSimplex 1).continuous.comp
    (continuous_pi (fun _ => continuous_id)))
  source' := by rw [duffy_one_zero,face_vertex]
  target' := by rw [duffy_one_one,face_vertex]

lemma edgePath_add : ((edgePath 0).trans (edgePath 2)).Homotopic (edgePath 1) := by
  have : ContractibleSpace (Std 2) := contractibleSpace_std 2
  exact SimplyConnectedSpace.paths_homotopic _ _

variable {Y : Type u} [TopologicalSpace Y] {y : Y}

def mappedEdge (F : C(Std 2,Y)) (hF : ∀ i : Fin 3, F (Convexity.StdSimplex.single i) = y)
    (i : Fin 3) : Path y y where
  toFun a := F (edgePath i a)
  continuous_toFun := F.continuous.comp (edgePath i).continuous
  source' := (congrArg F (edgePath i).source).trans (hF _)
  target' := (congrArg F (edgePath i).target).trans (hF _)

lemma mappedEdge_add (F : C(Std 2,Y)) (hF : ∀ i : Fin 3, F (Convexity.StdSimplex.single i) = y) :
    ((mappedEdge F hF 0).trans (mappedEdge F hF 2)).Homotopic (mappedEdge F hF 1) := by
  obtain ⟨H⟩ := edgePath_add.map F
  refine ⟨{
    toHomotopy := {
      toContinuousMap := H.toContinuousMap
      map_zero_left := ?_
      map_one_left := ?_ }
    prop' := ?_ }⟩
  · intro a
    exact (H.apply_zero a).trans (congrArg (fun p => p a)
      (Path.map_trans (edgePath 0) (edgePath 2) F.continuous))
  · intro a
    exact H.apply_one a
  · intro t a ha
    exact (H.eq_fst t ha).trans (congrArg (fun p => p a)
      (Path.map_trans (edgePath 0) (edgePath 2) F.continuous))

end TrianglePath

namespace DuffyTriangle

lemma triangle_doubleBoundary : ∀ n (t : Fin n → I) (s : Std 2),
    s ∈ DoubleBoundary 2 → triangle n (t,s) ∈ DoubleBoundary (n+2)
  | 0,_,_,hs => hs
  | n+1,_,_,hs => doubleBoundary_cone _ _ (triangle_doubleBoundary n _ _ hs)

lemma vertex_doubleBoundary (i : Fin 3) : Convexity.StdSimplex.single (R := ℝ) i ∈ DoubleBoundary 2 := by
  fin_cases i
  · exact ⟨1,2,by decide,by simp,by simp⟩
  · exact ⟨0,2,by decide,by simp,by simp⟩
  · exact ⟨0,1,by decide,by simp,by simp⟩

variable {X : Type u} [TopologicalSpace X] {x : X}

lemma looped_vertex (n : ℕ) (F : C(Std (n+2),X))
    (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (he : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x)
    (i : Fin 3) : looped n F h₂ he (Convexity.StdSimplex.single i) = GenLoop.const := by
  ext t
  exact h₂ _ (triangle_doubleBoundary n t _ (vertex_doubleBoundary i))

end DuffyTriangle



namespace LoopPath
variable {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}

def fromPath (P : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const) :
    GenLoop (Fin (n+1)) X x :=
  ⟨⟨fun t => P (t (Fin.last n)) (Fin.init t), by
    exact ((continuous_subtype_val.comp P.continuous).comp (continuous_apply (Fin.last n))).eval
      (continuous_pi (fun i : Fin n => continuous_apply i.castSucc))⟩,by
    rintro t ⟨i,hi⟩
    change P (t (Fin.last n)) (Fin.init t) = x
    induction i using Fin.lastCases with
    | last =>
      rcases hi with hi | hi
      · rw [hi,P.source]; rfl
      · rw [hi,P.target]; rfl
    | cast i => exact (P (t (Fin.last n))).2 _ ⟨i,hi⟩⟩

@[simp] lemma fromPath_apply (P : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const)
    (t : Fin (n+1) → I) : fromPath P t = P (t (Fin.last n)) (Fin.init t) := rfl

lemma fromPath_trans (P Q : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const) :
    fromPath (P.trans Q) = GenLoop.transAt (Fin.last n) (fromPath P) (fromPath Q) := by
  ext t
  simp only [fromPath_apply,Path.trans_apply,GenLoop.transAt,GenLoop.coe_copy,
    Function.update_self]
  split_ifs with h
  · congr 1
    · rw [Set.projIcc_of_mem _ (show 2*(t (Fin.last n):ℝ) ∈ Set.Icc 0 1 from
        ⟨by linarith [(t (Fin.last n)).2.1],by linarith⟩)]
    · funext i
      simp [Fin.init]
  · congr 1
    · rw [Set.projIcc_of_mem _ (show 2*(t (Fin.last n):ℝ)-1 ∈ Set.Icc 0 1 from
        ⟨by linarith,by linarith [(t (Fin.last n)).2.2]⟩)]
    · funext i
      simp [Fin.init]

def fromHomotopy {P Q : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const}
    (H : P.Homotopy Q) : (fromPath P).1.HomotopyRel (fromPath Q).1 (Cube.boundary (Fin (n+1))) where
  toHomotopy :=
  { toFun z := H (z.1,z.2 (Fin.last n)) (Fin.init z.2)
    continuous_toFun := ((continuous_subtype_val.comp H.continuous).comp
      (continuous_fst.prodMk ((continuous_apply (Fin.last n)).comp continuous_snd))).eval
        (continuous_pi (fun i : Fin n => (continuous_apply i.castSucc).comp continuous_snd))
    map_zero_left := fun t => congrArg (fun p : GenLoop (Fin n) X x => p (Fin.init t))
      (H.apply_zero (t (Fin.last n)))
    map_one_left := fun t => congrArg (fun p : GenLoop (Fin n) X x => p (Fin.init t))
      (H.apply_one (t (Fin.last n))) }
  prop' := by
    rintro a t ⟨i,hi⟩
    rw [(fromPath P).2 t ⟨i,hi⟩]
    induction i using Fin.lastCases with
    | last =>
      rcases hi with hi | hi
      · change H (a,t (Fin.last n)) (Fin.init t) = x
        rw [hi,H.source]; rfl
      · change H (a,t (Fin.last n)) (Fin.init t) = x
        rw [hi,H.target]; rfl
    | cast i => exact (H (a,t (Fin.last n))).2 _ ⟨i,hi⟩

end LoopPath

open DuffyTriangle

namespace SimplexAddition
variable {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}

def basedFace (F : C(Std (n+2),X)) (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (i : Fin (n+3)) : SphereMap (n+1) X x :=
  ⟨F.comp (face i),by
    rintro s ⟨j,hj⟩
    apply h₂
    refine ⟨i,i.succAbove j,?_,face_zero i s,?_⟩
    · exact (Fin.succAbove_ne i j).symm
    · exact (face_succAbove i s j).trans hj⟩

lemma loop_face (F : C(Std (n+2),X)) (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (he : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x)
    (i : Fin 3) : loop (basedFace F h₂ (lastFace n i)) =
      LoopPath.fromPath (TrianglePath.mappedEdge (looped n F h₂ he) (looped_vertex n F h₂ he) i) := by
  ext t
  change F (face (lastFace n i) (toSimplex (n+1) t)) =
    F (triangle n (Fin.init t,face i (toSimplex 1 (fun _ => t (Fin.last n)))))
  rw [triangle_face,edge_cube,Fin.snoc_init_self]

theorem three_face (F : C(Std (n+2),X)) (h₂ : ∀ s ∈ DoubleBoundary (n+2), F s = x)
    (he : ∀ i : Fin (n+3), i.val < n → F.comp (face i) = ContinuousMap.const _ x) :
    homotopyClass (basedFace F h₂ (lastFace n 1)) =
      homotopyClass (basedFace F h₂ (lastFace n 2)) *
        homotopyClass (basedFace F h₂ (lastFace n 0)) := by
  let p := loop (basedFace F h₂ (lastFace n 0))
  let q := loop (basedFace F h₂ (lastFace n 2))
  have hrel : GenLoop.Homotopic (loop (basedFace F h₂ (lastFace n 1)))
      (GenLoop.transAt (Fin.last n) p q) := by
    obtain ⟨H⟩ := TrianglePath.mappedEdge_add (looped n F h₂ he) (looped_vertex n F h₂ he)
    dsimp only [p,q]
    rw [loop_face F h₂ he 0,loop_face F h₂ he 1,loop_face F h₂ he 2,← LoopPath.fromPath_trans]
    exact ⟨(LoopPath.fromHomotopy H).symm⟩
  exact (Quotient.sound hrel).trans
    (HomotopyGroup.mul_spec (i := Fin.last n) (p := q) (q := p)).symm

end SimplexAddition

end Novikov.Serre.Duffy
