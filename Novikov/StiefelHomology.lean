module

public import Novikov.UnitaryChern
public import Novikov.LinearClassifying
public import Novikov.ThomSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Set Filter Topology Convexity
open scoped Simplicial Matrix

def InjectiveMatrices (q k : ℕ) : Set (Fin q → Fin k → ℝ) :=
  Set.ofPred fun A => ((Matrix.of A)ᵀ*Matrix.of A).det≠0

theorem isOpen_injectiveMatrices (q k : ℕ) : IsOpen (InjectiveMatrices q k) := by
  have h : Continuous fun A : Fin q → Fin k → ℝ => ((Matrix.of A)ᵀ*Matrix.of A).det :=
    ((show Continuous fun A : Fin q → Fin k → ℝ => Matrix.of A from continuous_id).matrix_transpose.matrix_mul
      (show Continuous fun A : Fin q → Fin k → ℝ => Matrix.of A from continuous_id)).matrix_det
  exact isOpen_ne.preimage h

theorem mem_injectiveMatrices_of_mulVec {q k : ℕ} (A : Fin q → Fin k → ℝ)
    (h : ∀ v : Fin k → ℝ, Matrix.of A *ᵥ v=0 → v=0) : A∈InjectiveMatrices q k := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine hv (h v ?_)
  have h₁ : (Matrix.of A *ᵥ v) ⬝ᵥ (Matrix.of A *ᵥ v)=0 := by
    have h₂ : v ⬝ᵥ (((Matrix.of A)ᵀ*Matrix.of A) *ᵥ v)=0 := by rw [hz,dotProduct_zero]
    rwa [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose] at h₂
  exact dotProduct_self_eq_zero.mp h₁

theorem exists_generic_matrix (n q k : ℕ) (h : n+k<q) {ι : Type*} [Finite ι]
    (P : ι → (Fin n → ℝ) → Fin q → Fin k → ℝ) (hP : ∀ i, ContDiff ℝ 1 (P i)) :
    ∃ B : Fin q → Fin k → ℝ, ∀ i μ, ∀ t ∈ Ioc (0 : ℝ) 1,
      (1-t) • P i μ+t • B∈InjectiveMatrices q k := by
  classical
  by_cases hk : k=0
  · subst hk
    exact ⟨0,fun _ _ _ _ => mem_injectiveMatrices_of_mulVec _ fun v _ => funext fun x => x.elim0⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0,fun i => isEmptyElim i⟩
  have : Nonempty (ι × Fin k) := ⟨(Classical.choice hι,⟨0,Nat.pos_of_ne_zero hk⟩)⟩
  let E (c : Fin k) := (Fin n → ℝ) × ℝ × ({l : Fin k // l≠c} → ℝ) × (Fin q → {l : Fin k // l≠c} → ℝ)
  let M (c : Fin k) (w : {l : Fin k // l≠c} → ℝ) (N : Fin q → {l : Fin k // l≠c} → ℝ) : Fin q → Fin k → ℝ :=
    fun r l => if h : l=c then -∑ l', w l'*N r l' else N r ⟨l,h⟩
  let Φ (x : ι × Fin k) (y : E x.2) : Fin q → Fin k → ℝ :=
    (y.2.1)⁻¹ • (M x.2 y.2.2.1 y.2.2.2-(1-y.2.1) • P x.1 y.1)
  let s (c : Fin k) : Set (E c) := Set.ofPred fun y => 0<y.2.1
  have hM (c : Fin k) : ContDiff ℝ 1 fun y : E c => M c y.2.2.1 y.2.2.2 := by
    refine contDiff_pi.mpr fun r => contDiff_pi.mpr fun l => ?_
    have hN (l' : {l : Fin k // l≠c}) : ContDiff ℝ 1 fun y : E c => y.2.2.2 r l' :=
      contDiff_pi.mp (contDiff_pi.mp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) r) l'
    have hw (l' : {l : Fin k // l≠c}) : ContDiff ℝ 1 fun y : E c => y.2.2.1 l' :=
      contDiff_pi.mp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) l'
    by_cases hl : l=c
    · simp only [M,dite_eq_left hl]
      exact (ContDiff.sum fun l' _ => (hw l').mul (hN l')).neg
    · simp only [M,dite_eq_right hl]
      exact hN ⟨l,hl⟩
  have hΦ (x : ι × Fin k) : ContDiffOn ℝ 1 (Φ x) (s x.2) := by
    have ht : ContDiff ℝ 1 fun y : E x.2 => y.2.1 := contDiff_fst.comp contDiff_snd
    refine ContDiffOn.smul (ht.contDiffOn.inv fun y hy => ne_of_gt hy) (ContDiff.contDiffOn ?_)
    exact (hM x.2).sub ((contDiff_const.sub ht).smul ((hP x.1).comp contDiff_fst))
  have hd : dimH (⋃ x : ι × Fin k,Φ x '' s x.2)<Module.finrank ℝ (Fin q → Fin k → ℝ) := by
    have htarget : Module.finrank ℝ (Fin q → Fin k → ℝ)=q*k := by
      rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        Module.finrank_fin_fun,smul_eq_mul]
    have hE (c : Fin k) : Module.finrank ℝ (E c)<q*k := by
      have hc : Fintype.card {l : Fin k // l≠c}=k-1 := by
        rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype_eq]
      have h₁ : Module.finrank ℝ (E c)=n+(1+((k-1)+q*(k-1))) := by
        simp only [E,Module.finrank_prod,Module.finrank_self,Module.finrank_pi_fintype,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,hc,mul_one]
      have h₂ : q*k=q*(k-1)+q := by
        have h₃ : k=k-1+1 := by have := c.isLt; omega
        conv_lhs => rw [h₃]
        rw [Nat.mul_add,Nat.mul_one]
      have := c.isLt
      omega
    rw [dimH_iUnion,htarget]
    have h₁ (x : ι × Fin k) : dimH (Φ x '' s x.2)≤(Module.finrank ℝ (E x.2) : ENNReal) := by
      refine (DifferentiableOn.dimH_image_le ((hΦ x).differentiableOn one_ne_zero)).trans ?_
      exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank _)
    have h₂ : (⨆ x : ι × Fin k,dimH (Φ x '' s x.2))≤((q*k-1 : ℕ) : ENNReal) := by
      refine iSup_le fun x => (h₁ x).trans ?_
      have := hE x.2
      exact_mod_cast (show Module.finrank ℝ (E x.2)≤q*k-1 by omega)
    refine h₂.trans_lt ?_
    have := hE ⟨0,Nat.pos_of_ne_zero hk⟩
    exact_mod_cast (show q*k-1<q*k by omega)
  obtain ⟨B,hB⟩ := (dense_compl_of_dimH_lt_finrank hd).nonempty
  refine ⟨B,fun i μ t ht => mem_injectiveMatrices_of_mulVec _ fun v hv => ?_⟩
  by_contra hne
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hne
  have hc' : v c≠0 := hc
  let w : {l : Fin k // l≠c} → ℝ := fun l => v l.val/v c
  let N : Fin q → {l : Fin k // l≠c} → ℝ := fun r l => ((1-t) • P i μ+t • B) r l.val
  have hcol : M c w N=(1-t) • P i μ+t • B := by
    funext r l
    by_cases hl : l=c
    · subst hl
      simp only [M,dite_eq_left]
      have h₁ : ∑ l', ((1-t) • P i μ+t • B) r l'*v l'=0 := congrFun hv r
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ l)] at h₁
      have h₂ : ∑ l' : {x : Fin k // x≠l},w l'*N r l'=
          (∑ l'∈Finset.univ.erase l,((1-t) • P i μ+t • B) r l'*v l')/v l := by
        rw [Finset.sum_div]
        refine (Finset.sum_bij' (fun a _ => a.val) (fun a ha => ⟨a,(Finset.mem_erase.mp ha).1⟩)
          (fun a _ => Finset.mem_erase.mpr ⟨a.property,Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => rfl) (fun _ _ => rfl) fun a _ => ?_)
        simp only [w,N]
        ring
      rw [h₂,eq_neg_of_add_eq_zero_left h₁]
      field_simp
    · simp only [M,dite_eq_right hl]
      rfl
  refine hB (mem_iUnion.mpr ⟨(i,c),(μ,t,w,N),ht.1,?_⟩)
  change t⁻¹ • (M c w N-(1-t) • P i μ)=B
  rw [hcol,add_sub_cancel_left,inv_smul_smul₀ ht.1.ne']

def bernsteinPoint {n : SimplexCategory} {N : ℕ} [NeZero N] (w : Fin N → Fin (n.len+1)) : Weight n :=
  StdSimplex.map w StdSimplex.barycenter

def bernsteinMass {n : SimplexCategory} {N : ℕ} (w : Fin N → Fin (n.len+1)) (x : Weight n) : ℝ :=
  ∏ t, x.weights (w t)

theorem bernsteinMass_nonneg {n : SimplexCategory} {N : ℕ} (w : Fin N → Fin (n.len+1)) (x : Weight n) :
    0≤bernsteinMass w x := Finset.prod_nonneg fun _ _ => x.nonneg _

theorem bernstein_weights_sum {n : SimplexCategory} (x : Weight n) : ∑ i, x.weights i=1 := by
  have h := x.total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

theorem bernsteinMass_sum {n : SimplexCategory} (N : ℕ) (x : Weight n) :
    ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x=1 := by
  unfold bernsteinMass
  rw [←Fintype.prod_sum (fun _ : Fin N => fun i => x.weights i)]
  simp only [bernstein_weights_sum,Finset.prod_const_one]

theorem bernsteinPoint_weights {n : SimplexCategory} {N : ℕ} [NeZero N] (w : Fin N → Fin (n.len+1))
    (i : Fin (n.len+1)) : (bernsteinPoint w).weights i=(∑ t, if w t=i then (1:ℝ) else 0)/N := by
  unfold bernsteinPoint
  rw [StdSimplex.weights_map,Finsupp.mapDomain,Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ => by simp),Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp [StdSimplex.weights_barycenter_apply]

section Bernstein

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def bernstein {n : SimplexCategory} (N : ℕ) [NeZero N] (f : Weight n → V) (x : Weight n) : V :=
  ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x • f (bernsteinPoint w)

theorem bernsteinMass_weightMap {m n : SimplexCategory} {N : ℕ} (θ : m ⟶ n) (x : Weight m)
    (v : Fin N → Fin (n.len+1)) :
    bernsteinMass v (weightMap θ x)=
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → Fin (m.len+1) => θ.toOrderHom ∘ w=v),bernsteinMass w x := by
  classical
  have h₁ (j : Fin (n.len+1)) : (weightMap θ x).weights j=
      ∑ i ∈ Finset.univ.filter (fun i => θ.toOrderHom i=j),x.weights i := by
    change (StdSimplex.map θ x).weights j=_
    rw [StdSimplex.weights_map,Finsupp.mapDomain,Finsupp.sum_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply
  unfold bernsteinMass
  simp only [h₁]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Fintype.mem_piFinset,Finset.mem_filter,Finset.mem_univ,true_and,funext_iff,Function.comp_apply]

theorem bernsteinPoint_weightMap {m n : SimplexCategory} {N : ℕ} [NeZero N] (θ : m ⟶ n)
    (w : Fin N → Fin (m.len+1)) : weightMap θ (bernsteinPoint w)=bernsteinPoint (n:=n) (θ.toOrderHom ∘ w) := by
  change StdSimplex.map θ (StdSimplex.map w StdSimplex.barycenter)=
    StdSimplex.map (θ.toOrderHom ∘ w) StdSimplex.barycenter
  exact (StdSimplex.map_map _ _ _).trans rfl

theorem bernstein_weightMap {m n : SimplexCategory} (N : ℕ) [NeZero N] (θ : m ⟶ n) (f : Weight n → V)
    (x : Weight m) : bernstein N (fun y => f (weightMap θ y)) x=bernstein N f (weightMap θ x) := by
  classical
  unfold bernstein
  simp only [bernsteinMass_weightMap,Finset.sum_smul]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
    (g:=fun w : Fin N → Fin (m.len+1) => θ.toOrderHom ∘ w) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
  rw [bernsteinPoint_weightMap,(Finset.mem_filter.mp hw).2]

theorem bernstein_variance {n : SimplexCategory} (N : ℕ) (x : Weight n) (i : Fin (n.len+1)) :
    ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(∑ t,((if w t=i then (1:ℝ) else 0)-x.weights i))^2≤N := by
  classical
  let g (a : Fin (n.len+1)) : ℝ := (if a=i then 1 else 0)-x.weights i
  have hx1 : x.weights i≤1 := by
    rw [←bernstein_weights_sum x]
    exact Finset.single_le_sum (fun a _ => x.nonneg a) (Finset.mem_univ i)
  have hg0 : ∑ a,x.weights a*g a=0 := by
    simp only [g,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,←Finset.sum_mul,bernstein_weights_sum,one_mul,sub_self]
  have hg1 : ∑ a,x.weights a*(g a*g a)≤1 := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans (bernstein_weights_sum x).le
    have h₁ : |g a|≤1 := by
      rw [abs_le]
      have : (0:ℝ)≤x.weights i := x.nonneg i
      simp only [g]
      split_ifs <;> constructor <;> linarith
    have h₂ : g a*g a≤1 := by
      have h₃ := abs_le.mp h₁
      nlinarith [h₃.1,h₃.2]
    exact mul_le_of_le_one_right (show (0:ℝ)≤x.weights a from x.nonneg a) h₂
  have key (s t : Fin N) : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(g (w s)*g (w t))=
      if s=t then ∑ a,x.weights a*(g a*g a) else 0 := by
    let h (u : Fin N) (a : Fin (n.len+1)) : ℝ := (if u=s then g a else 1)*(if u=t then g a else 1)
    have e₁ : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(g (w s)*g (w t))=
        ∏ u,∑ a,x.weights a*h u a := by
      rw [Fintype.prod_sum (fun u a => x.weights a*h u a)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e₂ : ∏ u,h u (w u)=g (w s)*g (w t) := by
        simp only [h,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
      rw [Finset.prod_mul_distrib,e₂]
      rfl
    rw [e₁]
    split_ifs with hst
    · subst hst
      rw [Finset.prod_eq_single s]
      · simp only [h,ite_true]
      · intro u _ hu
        simp only [h,ite_eq_right hu,mul_one,bernstein_weights_sum]
      · exact fun hs => (hs (Finset.mem_univ _)).elim
    · refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp only [h,ite_true,ite_eq_right hst,mul_one]
      exact hg0
  have e : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(∑ t,g (w t))^2=
      ∑ _s : Fin N,∑ a,x.weights a*(g a*g a) := by
    have e₁ : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(∑ t,g (w t))^2=
        ∑ s : Fin N,∑ t : Fin N,∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(g (w s)*g (w t)) := by
      have e₂ (w : Fin N → Fin (n.len+1)) : bernsteinMass w x*(∑ t,g (w t))^2=
          ∑ s : Fin N,∑ t : Fin N,bernsteinMass w x*(g (w s)*g (w t)) := by
        rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      simp only [e₂]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [e₁]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun t _ => key s t,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  refine e.le.trans ((Finset.sum_le_sum fun _ _ => hg1).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

def weightCoordinates (n : SimplexCategory) (x : Weight n) : Fin (n.len+1) → ℝ := fun i => x.weights i

theorem isEmbedding_weightCoordinates (n : SimplexCategory) : IsEmbedding (weightCoordinates n) :=
  StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len+1))

theorem bernstein_uniform {n : SimplexCategory} (f : C(Weight n,V)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N) (x : Weight n), dist (bernstein N f x) (f x)<ε := by
  classical
  let e := (isEmbedding_weightCoordinates n).toHomeomorph
  have hK : IsCompact (range (weightCoordinates n)) := by
    exact isCompact_range (isEmbedding_weightCoordinates n).continuous
  have : CompactSpace (range (weightCoordinates n)) := isCompact_iff_compactSpace.mp hK
  let F : C(range (weightCoordinates n),V) := f.comp ⟨e.symm,e.symm.continuous⟩
  have hF : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hF (ε/2) (half_pos hε)
  have : CompactSpace (Weight n) := e.symm.compactSpace
  obtain ⟨C,hC⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
  have hC0 : 0≤C := (norm_nonneg _).trans (hC _ (mem_range_self (StdSimplex.single 0)))
  have ht : Tendsto (fun N : ℕ => 2*C*((n.len+1 : ℕ)/δ^2)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with N hN hN0 x
  have hNpos : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0.out)
  let D (w : Fin N → Fin (n.len+1)) : ℝ := ∑ i,((bernsteinPoint (n:=n) w).weights i-x.weights i)^2
  have hD (w : Fin N → Fin (n.len+1)) : ‖f (bernsteinPoint w)-f x‖≤ε/2+2*C*(D w/δ^2) := by
    have hD0 : 0≤D w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hd : dist (e (bernsteinPoint (n:=n) w)) (e x)<δ
    · have h₁ := h hd
      have h₂ : dist (f (bernsteinPoint w)) (f x)<ε/2 := by
        simpa only [F,ContinuousMap.comp_apply,ContinuousMap.coe_mk,e.symm_apply_apply] using h₁
      rw [←dist_eq_norm]
      have : 0≤2*C*(D w/δ^2) := mul_nonneg (by linarith) (div_nonneg hD0 (sq_nonneg _))
      linarith
    · have h₁ : δ^2≤D w := by
        by_contra hc
        refine hd ?_
        rw [Subtype.dist_eq,dist_pi_lt_iff hδ]
        intro i
        change dist ((bernsteinPoint (n:=n) w).weights i) (x.weights i)<δ
        rw [Real.dist_eq]
        refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ (not_le.mp hc)) hδ.le
        exact Finset.single_le_sum (f:=fun i => ((bernsteinPoint (n:=n) w).weights i-x.weights i)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h₂ : 1≤D w/δ^2 := (one_le_div (pow_pos hδ 2)).mpr h₁
      have h₃ : ‖f (bernsteinPoint w)-f x‖≤2*C := by
        refine (norm_sub_le _ _).trans ?_
        rw [two_mul]
        exact add_le_add (hC _ (mem_range_self _)) (hC _ (mem_range_self _))
      have h₄ : 2*C≤2*C*(D w/δ^2) := le_mul_of_one_le_right (by linarith) h₂
      linarith
  have hDsum : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*D w≤(n.len+1 : ℕ)/N := by
    have h₁ (w : Fin N → Fin (n.len+1)) (i : Fin (n.len+1)) :
        (bernsteinPoint (n:=n) w).weights i-x.weights i=
          (∑ t,((if w t=i then (1:ℝ) else 0)-x.weights i))/N := by
      rw [bernsteinPoint_weights,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have h₂ : ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*D w=
        ∑ i : Fin (n.len+1),(∑ w : Fin N → Fin (n.len+1),
          bernsteinMass w x*(∑ t,((if w t=i then (1:ℝ) else 0)-x.weights i))^2)/N^2 := by
      simp only [D,h₁,Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←Finset.sum_div,div_pow,mul_div_assoc]
    rw [h₂]
    have h₃ (i : Fin (n.len+1)) : (∑ w : Fin N → Fin (n.len+1),
        bernsteinMass w x*(∑ t,((if w t=i then (1:ℝ) else 0)-x.weights i))^2)/(N:ℝ)^2≤1/N := by
      rw [div_le_div_iff₀ (pow_pos hNpos 2) hNpos,one_mul,sq]
      exact mul_le_mul_of_nonneg_right (bernstein_variance N x i) hNpos.le
    refine (Finset.sum_le_sum fun i _ => h₃ i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  have hsum : bernstein N f x-f x=∑ w : Fin N → Fin (n.len+1),bernsteinMass w x • (f (bernsteinPoint w)-f x) := by
    unfold bernstein
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,bernsteinMass_sum,one_smul]
  rw [dist_eq_norm,hsum]
  have h₁ : ‖∑ w : Fin N → Fin (n.len+1),bernsteinMass w x • (f (bernsteinPoint w)-f x)‖≤
      ε/2+2*C/δ^2*∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*D w := by
    refine (norm_sum_le _ _).trans ?_
    have h₂ : ε/2+2*C/δ^2*∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*D w=
        ∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(ε/2+2*C*(D w/δ^2)) := by
      have h₃ : ε/2=∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*(ε/2) := by
        rw [←Finset.sum_mul,bernsteinMass_sum,one_mul]
      conv_lhs => rw [h₃]
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [h₂]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (bernsteinMass_nonneg w x)]
    exact mul_le_mul_of_nonneg_left (hD w) (bernsteinMass_nonneg w x)
  refine h₁.trans_lt ?_
  have h₂ : 2*C/δ^2*∑ w : Fin N → Fin (n.len+1),bernsteinMass w x*D w≤2*C*((n.len+1 : ℕ)/δ^2)/N := by
    refine (mul_le_mul_of_nonneg_left hDsum (div_nonneg (by linarith) (sq_nonneg _))).trans_eq ?_
    ring
  linarith

end Bernstein

def edgeWeight {m : SimplexCategory} (e : m ⟶ ⦋1⦌) (x : Weight m) : ℝ :=
  (StdSimplex.map (fun v => (e.toOrderHom v : Fin 2)) x).weights (1 : Fin 2)

theorem edgeWeight_eq_sum {m : SimplexCategory} (e : m ⟶ ⦋1⦌) (x : Weight m) :
    edgeWeight e x=∑ v : Fin (m.len+1),if (e.toOrderHom v : Fin 2)=1 then x.weights v else 0 := by
  unfold edgeWeight
  rw [StdSimplex.weights_map,Finsupp.mapDomain,Finsupp.sum_apply,Finsupp.sum_fintype _ _ (fun _ => by simp)]
  exact Finset.sum_congr rfl fun v _ => Finsupp.single_apply

theorem edgeWeight_mem {m : SimplexCategory} (e : m ⟶ ⦋1⦌) (x : Weight m) : edgeWeight e x∈Icc (0:ℝ) 1 := by
  rw [edgeWeight_eq_sum]
  have h (v : Fin (m.len+1)) : (0:ℝ)≤x.weights v := x.nonneg v
  refine ⟨Finset.sum_nonneg fun v _ => ?_,?_⟩
  · split_ifs
    · exact h v
    · exact le_rfl
  · rw [←bernstein_weights_sum x]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · exact le_rfl
    · exact h v

theorem continuous_edgeWeight {m : SimplexCategory} (e : m ⟶ ⦋1⦌) : Continuous fun x => edgeWeight e x := by
  simp only [edgeWeight_eq_sum]
  refine continuous_finsetSum _ fun v _ => ?_
  split_ifs
  · exact (continuous_apply v).comp (isEmbedding_weightCoordinates m).continuous
  · exact continuous_const

theorem edgeWeight_comp {m m' : SimplexCategory} (θ : m' ⟶ m) (e : m ⟶ ⦋1⦌) (x : Weight m') :
    edgeWeight (θ ≫ e) x=edgeWeight e (weightMap θ x) := by
  unfold edgeWeight
  exact congrArg (fun y : StdSimplex ℝ (Fin 2) => y.weights 1)
    (StdSimplex.map_map x (fun v : Fin (m'.len+1) => θ.toOrderHom v)
      (fun v : Fin (m.len+1) => (e.toOrderHom v : Fin 2))).symm

theorem edgeWeight_const {m : SimplexCategory} (i : Fin 2) (x : Weight m) :
    edgeWeight (SimplexCategory.const m ⦋1⦌ i) x=if i=1 then 1 else 0 := by
  rw [edgeWeight_eq_sum]
  change (∑ v : Fin (m.len+1),if i=1 then x.weights v else 0)=_
  split_ifs
  · exact bernstein_weights_sum x
  · exact Finset.sum_const_zero

def singularValue {Y : TopCat.{0}} {S : SSet.{0}} (G : S ⟶ TopCat.toSSet.obj Y) {m : SimplexCategory}
    (s : S.obj (op m)) : C(Weight m,Y) :=
  Y.toSSetObjEquiv (op m) (G.app (op m) s)

theorem singularValue_map {Y : TopCat.{0}} {S : SSet.{0}} (G : S ⟶ TopCat.toSSet.obj Y)
    {m m' : SimplexCategory} (θ : m' ⟶ m) (s : S.obj (op m)) (x : Weight m') :
    singularValue G (S.map θ.op s) x=singularValue G s (weightMap θ x) := by
  have h₁ : G.app (op m') (S.map θ.op s)=(TopCat.toSSet.obj Y).map θ.op (G.app (op m) s) :=
    ConcreteCategory.congr_hom (G.naturality θ.op) s
  unfold singularValue
  rw [h₁]
  exact TopCat.toSSetObjEquiv_naturality_apply θ (G.app (op m) s) x

theorem singularSimplex_map (Y : TopCat.{0}) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (f : C(Weight m.unop,Y)) :
    (TopCat.toSSet.obj Y).map θ ((Y.toSSetObjEquiv m).symm f)=
      (Y.toSSetObjEquiv m').symm (f.comp (weightMap θ.unop)) := by
  apply (Y.toSSetObjEquiv m').injective
  rw [Equiv.apply_symm_apply]
  refine ContinuousMap.ext fun x => ?_
  refine (TopCat.toSSetObjEquiv_naturality_apply θ.unop ((Y.toSSetObjEquiv m).symm f) x).trans ?_
  exact congrArg (fun g : C(Weight m.unop,Y) => g (weightMap θ.unop x)) (Equiv.apply_symm_apply _ f)

theorem straightLine_homology {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {U : Set E} {S : SSet.{0}} (F₀ F₁ : S ⟶ TopCat.toSSet.obj (TopCat.of U))
    (h : ∀ (m : SimplexCategory) (s : S.obj (op m)) (x : Weight m), ∀ t ∈ Icc (0:ℝ) 1,
      (1-t) • (show U from singularValue F₀ s x).val+t • (show U from singularValue F₁ s x).val∈U)
    (j : ℕ) : homologyMap (freeSimplicialComplexMap F₀) j=homologyMap (freeSimplicialComplexMap F₁) j := by
  let X := TopCat.of U
  let v (G : S ⟶ TopCat.toSSet.obj (TopCat.of U)) {m : SimplexCategory} (s : S.obj (op m)) : C(Weight m,U) :=
    singularValue G s
  let H (m : SimplexCategory) (s : S.obj (op m)) (e : m ⟶ ⦋1⦌) : C(Weight m,U) :=
    ⟨fun x => ⟨(1-edgeWeight e x) • (v F₀ s x).val+edgeWeight e x • (v F₁ s x).val,
      h m s x _ (edgeWeight_mem e x)⟩,
      (((continuous_const.sub (continuous_edgeWeight e)).smul (continuous_subtype_val.comp (v F₀ s).continuous)).add
        ((continuous_edgeWeight e).smul (continuous_subtype_val.comp (v F₁ s).continuous))).subtype_mk _⟩
  have hH {m m' : SimplexCategory} (θ : m' ⟶ m) (s : S.obj (op m)) (e : m ⟶ ⦋1⦌) (x : Weight m') :
      H m' (S.map θ.op s) (θ ≫ e) x=H m s e (weightMap θ x) := by
    apply Subtype.ext
    change (1-edgeWeight (θ ≫ e) x) • (v F₀ (S.map θ.op s) x).val+
        edgeWeight (θ ≫ e) x • (v F₁ (S.map θ.op s) x).val=
      (1-edgeWeight e (weightMap θ x)) • (v F₀ s (weightMap θ x)).val+
        edgeWeight e (weightMap θ x) • (v F₁ s (weightMap θ x)).val
    have h₀ : v F₀ (S.map θ.op s) x=v F₀ s (weightMap θ x) := singularValue_map F₀ θ s x
    have h₁ : v F₁ (S.map θ.op s) x=v F₁ s (weightMap θ x) := singularValue_map F₁ θ s x
    rw [edgeWeight_comp,h₀,h₁]
  refine freeSimplicialHomologyMap_homotopy (f:=F₀) (g:=F₁) ?_ j
  refine
    { h :=
        { app := fun m => TypeCat.ofHom fun p =>
            (X.toSSetObjEquiv m).symm (H m.unop p.1 (SSet.stdSimplex.objEquiv.{0} p.2))
          naturality := fun m m' θ => ?_ }
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · apply ConcreteCategory.hom_ext
    intro p
    have h₁ : H m'.unop (S.map θ p.1) (θ.unop ≫ SSet.stdSimplex.objEquiv.{0} p.2)=
        (H m.unop p.1 (SSet.stdSimplex.objEquiv.{0} p.2)).comp (weightMap θ.unop) :=
      ContinuousMap.ext fun x => hH θ.unop p.1 (SSet.stdSimplex.objEquiv.{0} p.2) x
    exact (congrArg (X.toSSetObjEquiv m').symm h₁).trans (singularSimplex_map X θ _).symm
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    apply (X.toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun x => ?_
    change X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm (H m.unop s (SimplexCategory.const m.unop ⦋1⦌ 0))) x=
      v F₀ (m:=m.unop) s x
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (1-edgeWeight (SimplexCategory.const m.unop ⦋1⦌ 0) x) • (v F₀ (m:=m.unop) s x).val+
      edgeWeight (SimplexCategory.const m.unop ⦋1⦌ 0) x • (v F₁ (m:=m.unop) s x).val=_
    rw [edgeWeight_const,ite_eq_right zero_ne_one,sub_zero,one_smul,zero_smul,add_zero]
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    apply (X.toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun x => ?_
    change X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm (H m.unop s (SimplexCategory.const m.unop ⦋1⦌ 1))) x=
      v F₁ (m:=m.unop) s x
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (1-edgeWeight (SimplexCategory.const m.unop ⦋1⦌ 1) x) • (v F₀ (m:=m.unop) s x).val+
      edgeWeight (SimplexCategory.const m.unop ⦋1⦌ 1) x • (v F₁ (m:=m.unop) s x).val=_
    rw [edgeWeight_const,ite_eq_left rfl,sub_self,zero_smul,one_smul,zero_add]
  · ext m p
    exact False.elim p.1.property

theorem freeSimplicialMap_eq_mapDomain {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (c : freeSimplicialChain S n) :
    freeSimplicialMap f n c=c.mapDomain (f.app (op ⦋n⦌)) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,Finsupp.mapDomain_zero]
  | add a b ha hb => rw [map_add,ha,hb,Finsupp.mapDomain_add]
  | single x r => rw [freeSimplicialMap_single,Finsupp.mapDomain_single]

theorem injective_homology_vanishing (q k j : ℕ) (h : j+1+k<q)
    (x : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (InjectiveMatrices q k)))).homology (j+1)) : x=0 := by
  classical
  let X := TopCat.of (InjectiveMatrices q k)
  let K := freeSimplicialComplex (TopCat.toSSet.obj X)
  obtain ⟨z,rfl⟩ := chainClass_surjective K (j+1) x
  let c : freeSimplicialChain (TopCat.toSSet.obj X) (j+1) := z.1
  rcases c.support.eq_empty_or_nonempty with hc | hc
  · have h₁ : z=0 := Subtype.ext (Finsupp.support_eq_empty.mp hc)
    rw [h₁,map_zero]
  let S : (TopCat.toSSet.obj X).Subcomplex :=
    { obj := fun m => Set.ofPred fun τ => ∃ σ∈c.support,∃ θ : m.unop ⟶ ⦋j+1⦌,
        (TopCat.toSSet.obj X).map θ.op σ=τ
      map := fun {m m'} f τ hτ => by
        obtain ⟨σ,hσ,θ,rfl⟩ := hτ
        exact ⟨σ,hσ,f.unop ≫ θ,ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_comp θ.op f) σ⟩ }
  let cS : freeSimplicialChain (S : SSet.{0}) (j+1) :=
    Finsupp.comapDomain (Subtype.val : S.obj (op ⦋j+1⦌) → _) c Subtype.val_injective.injOn
  have hcS : freeSimplicialMap S.ι (j+1) cS=c := by
    rw [freeSimplicialMap_eq_mapDomain]
    refine Finsupp.mapDomain_comapDomain _ Subtype.val_injective c fun σ hσ => ?_
    refine ⟨⟨σ,σ,hσ,𝟙 _,?_⟩,rfl⟩
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_id (op ⦋j+1⦌)) σ
  have hdc : K.d (j+1) j c=0 := z.2
  have hcycle : (freeSimplicialComplex (S : SSet.{0})).d (j+1) j cS=0 := by
    have h₁ := ConcreteCategory.congr_hom ((freeSimplicialComplexMap S.ι).comm (j+1) j) cS
    change K.d (j+1) j (freeSimplicialMap S.ι (j+1) cS)=
      freeSimplicialMap S.ι j ((freeSimplicialComplex (S : SSet.{0})).d (j+1) j cS) at h₁
    rw [hcS,hdc] at h₁
    refine Finsupp.mapDomain_injective (f:=(S.ι.app (op ⦋j⦌) : S.obj (op ⦋j⦌) → _)) Subtype.val_injective ?_
    exact (freeSimplicialMap_eq_mapDomain S.ι j _).symm.trans (h₁.symm.trans Finsupp.mapDomain_zero.symm)
  let w : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (S : SSet.{0})) (j+1)).g.hom :=
    ⟨cS,hcycle⟩
  have hx : chainClass K (j+1) z=
      homologyMap (freeSimplicialComplexMap S.ι) (j+1) (chainClass (freeSimplicialComplex (S : SSet.{0})) (j+1) w) := by
    rw [chainClass_natural]
    exact congrArg _ (Subtype.ext hcS.symm)
  let f (σ : TopCat.toSSet.obj X _⦋j+1⦌) : C(Weight ⦋j+1⦌,Fin q → Fin k → ℝ) :=
    (⟨Subtype.val,continuous_subtype_val⟩ : C(InjectiveMatrices q k,Fin q → Fin k → ℝ)).comp
      (X.toSSetObjEquiv (op ⦋j+1⦌) σ)
  let C₀ : Set (Fin q → Fin k → ℝ) := ⋃ σ∈c.support,range (f σ)
  have hC₀ : IsCompact C₀ := by
    refine c.support.isCompact_biUnion fun σ _ => ?_
    have : CompactSpace (Weight ⦋j+1⦌) := inferInstance
    exact isCompact_range (f σ).continuous
  have hC₀U : C₀⊆InjectiveMatrices q k := by
    refine iUnion₂_subset fun σ _ => range_subset_iff.mpr fun y => ?_
    exact (X.toSSetObjEquiv (op ⦋j+1⦌) σ y).property
  obtain ⟨δ,hδ,hδU⟩ := hC₀.exists_thickening_subset_open (isOpen_injectiveMatrices q k) hC₀U
  have hN : ∀ᶠ N : ℕ in atTop,∀ σ∈c.support,∀ (_ : NeZero N) (y : Weight ⦋j+1⦌),
      dist (bernstein N (f σ) y) (f σ y)<δ :=
    (eventually_all_finset c.support).mpr fun σ _ => bernstein_uniform (f σ) hδ
  obtain ⟨N,hN,hN1⟩ := (hN.and (eventually_ge_atTop 1)).exists
  have : NeZero N := ⟨by omega⟩
  let lam (μ : Fin (j+1) → ℝ) : Fin (j+2) → ℝ := Fin.cons (1-∑ i,μ i) μ
  let P (σ : c.support) (μ : Fin (j+1) → ℝ) : Fin q → Fin k → ℝ :=
    ∑ u : Fin N → Fin (j+2),(∏ t,lam μ (u t)) • f σ.val (bernsteinPoint (n:=⦋j+1⦌) u)
  have hlam (i : Fin (j+2)) : ContDiff ℝ 1 fun μ => lam μ i := by
    cases i using Fin.cases with
    | zero =>
      change ContDiff ℝ 1 fun μ : Fin (j+1) → ℝ => 1-∑ i,μ i
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ : Fin (j+1) => ℝ) i)
    | succ i =>
      change ContDiff ℝ 1 fun μ : Fin (j+1) → ℝ => μ i
      exact contDiff_apply ℝ (fun _ : Fin (j+1) => ℝ) i
  have hP (σ : c.support) : ContDiff ℝ 1 (P σ) :=
    ContDiff.sum fun u _ => (contDiff_prod fun t _ => hlam (u t)).smul contDiff_const
  have hPb (σ : c.support) (y : Weight ⦋j+1⦌) :
      bernstein N (f σ.val) y=P σ (fun i : Fin (j+1) => y.weights i.succ) := by
    have h₁ : lam (fun i : Fin (j+1) => y.weights i.succ)=fun i => y.weights i := by
      funext i
      cases i using Fin.cases with
      | zero =>
        change 1-∑ i : Fin (j+1),y.weights i.succ=y.weights 0
        have h₂ : ∑ i : Fin (j+2),y.weights i=1 := bernstein_weights_sum y
        rw [Fin.sum_univ_succ] at h₂
        rw [←h₂,add_sub_cancel_right]
      | succ i => rfl
    unfold bernstein bernsteinMass
    simp only [P,h₁]
  obtain ⟨B,hB⟩ := exists_generic_matrix (j+1) q k h P hP
  have hBU : B∈InjectiveMatrices q k := by
    obtain ⟨σ,hσ⟩ := hc
    have h₁ := hB ⟨σ,hσ⟩ 0 1 ⟨one_pos,le_rfl⟩
    rwa [sub_self,zero_smul,zero_add,one_smul] at h₁
  let g {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) : C(Weight m,Fin q → Fin k → ℝ) :=
    (⟨Subtype.val,continuous_subtype_val⟩ : C(InjectiveMatrices q k,Fin q → Fin k → ℝ)).comp
      (singularValue S.ι τ)
  have hg {m m' : SimplexCategory} (θ : m' ⟶ m) (τ : (S : SSet.{0}).obj (op m)) :
      g ((S : SSet.{0}).map θ.op τ)=(g τ).comp (weightMap θ) :=
    ContinuousMap.ext fun y => congrArg Subtype.val (singularValue_map S.ι θ τ y)
  have hgen {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) :
      ∃ σ : c.support,∃ θ : m ⟶ ⦋j+1⦌,g τ=(f σ.val).comp (weightMap θ) := by
    obtain ⟨σ,hσ,θ,hθ⟩ := τ.property
    refine ⟨⟨σ,hσ⟩,θ,ContinuousMap.ext fun y => ?_⟩
    change (X.toSSetObjEquiv (op m) τ.val y).val=_
    rw [←hθ]
    exact congrArg Subtype.val (TopCat.toSSetObjEquiv_naturality_apply θ σ y)
  have hbg {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) (y : Weight m) :
      dist (bernstein N (g τ) y) (g τ y)<δ ∧ g τ y∈C₀ ∧
        ∃ σ : c.support,∃ μ,bernstein N (g τ) y=P σ μ := by
    obtain ⟨σ,θ,he⟩ := hgen τ
    have h₁ : bernstein N (g τ) y=bernstein N (f σ.val) (weightMap θ y) := by
      rw [he]
      exact bernstein_weightMap N θ (f σ.val) y
    have h₂ : g τ y=f σ.val (weightMap θ y) := by
      rw [he]
      rfl
    refine ⟨?_,?_,σ,_,h₁.trans (hPb σ _)⟩
    · rw [h₁,h₂]
      exact hN σ.val σ.property inferInstance _
    · rw [h₂]
      exact mem_iUnion₂.mpr ⟨σ.val,σ.property,mem_range_self _⟩
  have hbU {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) (y : Weight m) :
      bernstein N (g τ) y∈InjectiveMatrices q k := by
    obtain ⟨h₁,h₂,_⟩ := hbg τ y
    exact hδU (Metric.mem_thickening_iff.mpr ⟨_,h₂,h₁⟩)
  have hbc {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) : Continuous (bernstein N (g τ)) := by
    refine continuous_finsetSum _ fun u _ => ?_
    refine Continuous.smul (f:=fun y => bernsteinMass u y) ?_ continuous_const
    exact continuous_finsetProd _ fun t _ =>
      (continuous_apply (u t)).comp (isEmbedding_weightCoordinates m).continuous
  let b {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) : C(Weight m,InjectiveMatrices q k) :=
    ⟨fun y => ⟨bernstein N (g τ) y,hbU τ y⟩,(hbc τ).subtype_mk _⟩
  let T : (S : SSet.{0}) ⟶ TopCat.toSSet.obj X :=
    { app := fun m => TypeCat.ofHom fun τ => (X.toSSetObjEquiv m).symm (b (m:=m.unop) τ)
      naturality := fun m m' θ => by
        apply ConcreteCategory.hom_ext
        intro τ
        have h₁ : b (m:=m'.unop) ((S : SSet.{0}).map θ τ)=(b (m:=m.unop) τ).comp (weightMap θ.unop) := by
          refine ContinuousMap.ext fun y => Subtype.ext ?_
          change bernstein N (g ((S : SSet.{0}).map θ.unop.op τ)) y=bernstein N (g τ) (weightMap θ.unop y)
          rw [hg θ.unop τ]
          exact bernstein_weightMap N θ.unop (g τ) y
        exact (congrArg (X.toSSetObjEquiv m').symm h₁).trans (singularSimplex_map X θ _).symm }
  have hTv {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) : singularValue T τ=b τ :=
    Equiv.apply_symm_apply _ _
  let pt := SSet.stdSimplex.{0}.obj ⦋0⦌
  have : ∀ m, Subsingleton (pt.obj m) := fun m => by
    refine ⟨fun a b => SSet.stdSimplex.objEquiv.{0}.injective ?_⟩
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α:=Fin 1) _ _
  let y₀ : (S : SSet.{0}) ⟶ pt :=
    { app := fun m => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const m.unop ⦋0⦌ 0)
      naturality := fun m m' θ => by
        apply ConcreteCategory.hom_ext
        intro τ
        exact Subsingleton.elim _ _ }
  let y₁ : pt ⟶ TopCat.toSSet.obj X :=
    { app := fun m => TypeCat.ofHom fun _ => (X.toSSetObjEquiv m).symm (ContinuousMap.const _ ⟨B,hBU⟩)
      naturality := fun m m' θ => by
        apply ConcreteCategory.hom_ext
        intro τ
        exact (singularSimplex_map X θ (ContinuousMap.const _ ⟨B,hBU⟩)).symm }
  have hCv {m : SimplexCategory} (τ : (S : SSet.{0}).obj (op m)) :
      singularValue (y₀ ≫ y₁) τ=ContinuousMap.const _ ⟨B,hBU⟩ :=
    Equiv.apply_symm_apply _ _
  have h₁ : homologyMap (freeSimplicialComplexMap S.ι) (j+1)=homologyMap (freeSimplicialComplexMap T) (j+1) := by
    refine straightLine_homology S.ι T (fun m τ y t ht => ?_) (j+1)
    rw [hTv]
    change (1-t) • g τ y+t • bernstein N (g τ) y∈InjectiveMatrices q k
    obtain ⟨h₂,h₃,_⟩ := hbg τ y
    refine hδU (Metric.mem_thickening_iff.mpr ⟨g τ y,h₃,?_⟩)
    exact convex_ball (g τ y) δ (Metric.mem_ball_self hδ) h₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h₂ : homologyMap (freeSimplicialComplexMap T) (j+1)=homologyMap (freeSimplicialComplexMap (y₀ ≫ y₁)) (j+1) := by
    refine straightLine_homology T (y₀ ≫ y₁) (fun m τ y t ht => ?_) (j+1)
    rw [hTv,hCv]
    change (1-t) • bernstein N (g τ) y+t • B∈InjectiveMatrices q k
    rcases ht.1.lt_or_eq with ht' | ht'
    · obtain ⟨_,_,σ,μ,h₃⟩ := hbg τ y
      rw [h₃]
      exact hB σ μ t ⟨ht',ht.2⟩
    · rw [←ht',sub_zero,one_smul,zero_smul,add_zero]
      exact hbU τ y
  rw [hx,h₁,h₂]
  change freeHomologyMap (y₀ ≫ y₁) (j+1) (chainClass (freeSimplicialComplex (S : SSet.{0})) (j+1) w)=0
  rw [freeHomologyMap_comp_apply]
  have h₃ : freeHomologyMap y₀ (j+1) (chainClass (freeSimplicialComplex (S : SSet.{0})) (j+1) w)=0 := by
    have := ModuleCat.subsingleton_of_isZero (point_homology_vanishing pt
      (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)) j)
    exact Subsingleton.elim _ _
  rw [h₃,map_zero]

theorem frame_injective {q k : ℕ} (A : Frame q k) : (fun i j => A.val i j)∈InjectiveMatrices q k := by
  change (A.valᵀ*A.val).det≠0
  rw [A.property,Matrix.det_one]
  exact one_ne_zero

def frameInclusion (q k : ℕ) : C(Frame q k,InjectiveMatrices q k) :=
  ⟨fun A => ⟨fun i j => A.val i j,frame_injective A⟩,continuous_subtype_val.subtype_mk _⟩

theorem exists_frame_retraction (q k : ℕ) :
    ∃ ρ : C(InjectiveMatrices q k,Frame q k), ∀ A, ρ (frameInclusion q k A)=A := by
  obtain ⟨S,hSc,hS⟩ := exists_continuous_matrix_root
    (⟨Subtype.val,continuous_subtype_val⟩ : C(PositiveForms k,Matrix (Fin k) (Fin k) ℝ)) (fun P => P.property)
  have hpos (A : InjectiveMatrices q k) : ((Matrix.of A.val)ᵀ*Matrix.of A.val).PosDef := by
    have h₁ : ((Matrix.of A.val)ᵀ*Matrix.of A.val).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.of A.val)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h₁.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.property))
  let Q : C(InjectiveMatrices q k,PositiveForms k) :=
    ⟨fun A => ⟨(Matrix.of A.val)ᵀ*Matrix.of A.val,hpos A⟩,by
      have h : Continuous fun A : InjectiveMatrices q k => Matrix.of A.val := continuous_subtype_val
      exact (h.matrix_transpose.matrix_mul h).subtype_mk _⟩
  let one : PositiveForms k := ⟨1,Matrix.PosDef.one⟩
  let R (A : InjectiveMatrices q k) : Matrix (Fin q) (Fin k) ℝ := Matrix.of A.val*((S (Q A))⁻¹)ᵀ*(S one)ᵀ
  have hR (A : InjectiveMatrices q k) : (R A)ᵀ*R A=1 := by
    have h₁ : (S (Q A))⁻¹*S (Q A)=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hS (Q A)).2)
    have h₂ : (S (Q A))⁻¹*((Matrix.of A.val)ᵀ*Matrix.of A.val)*((S (Q A))⁻¹)ᵀ=1 := by
      have h₃ : (Matrix.of A.val)ᵀ*Matrix.of A.val=S (Q A)*(S (Q A))ᵀ := (hS (Q A)).1.symm
      rw [h₃,←Matrix.mul_assoc,h₁,Matrix.one_mul,←Matrix.transpose_mul,h₁,Matrix.transpose_one]
    have h₄ : (R A)ᵀ*R A=S one*((S (Q A))⁻¹*((Matrix.of A.val)ᵀ*Matrix.of A.val)*((S (Q A))⁻¹)ᵀ)*(S one)ᵀ := by
      simp only [R,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [h₄,h₂,Matrix.mul_one]
    exact (hS one).1
  have hSQ : Continuous fun A => S (Q A) := hSc.comp Q.continuous
  have hinv : Continuous fun A => (S (Q A))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun A => ?_
    have h₁ : ContinuousAt (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) (S (Q A)) := by
      refine continuousAt_matrix_inv (S (Q A)) ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hS (Q A)).2
    exact ContinuousAt.comp (g:=Inv.inv) (f:=fun A => S (Q A)) h₁ hSQ.continuousAt
  have hRc : Continuous R := by
    have h : Continuous fun A : InjectiveMatrices q k => Matrix.of A.val := continuous_subtype_val
    exact (h.matrix_mul hinv.matrix_transpose).matrix_mul continuous_const
  refine ⟨⟨fun A => ⟨R A,hR A⟩,hRc.subtype_mk _⟩,fun A => Subtype.ext ?_⟩
  have h₁ : Q (frameInclusion q k A)=one := Subtype.ext A.property
  change A.val*((S (Q (frameInclusion q k A)))⁻¹)ᵀ*(S one)ᵀ=A.val
  rw [h₁,Matrix.mul_assoc,←Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hS one).2),Matrix.transpose_one,Matrix.mul_one]

theorem frame_homology_vanishing (q k j : ℕ) (h : j+1+k<q) :
    IsZero ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (Frame q k)))).homology (j+1)) := by
  obtain ⟨ρ,hρ⟩ := exists_frame_retraction q k
  let i : TopCat.of (Frame q k) ⟶ TopCat.of (InjectiveMatrices q k) := TopCat.ofHom (frameInclusion q k)
  let r : TopCat.of (InjectiveMatrices q k) ⟶ TopCat.of (Frame q k) := TopCat.ofHom ρ
  have hir : i ≫ r=𝟙 _ := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext hρ
  have hz (x : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (Frame q k)))).homology (j+1)) : x=0 := by
    have h₁ : TopCat.toSSet.map i ≫ TopCat.toSSet.map r=𝟙 _ := by
      rw [←Functor.map_comp,hir,CategoryTheory.Functor.map_id]
    rw [←freeHomologyMap_id_apply _ (j+1) x,←h₁,freeHomologyMap_comp_apply,
      injective_homology_vanishing q k j h (freeHomologyMap (TopCat.toSSet.map i) (j+1) x),map_zero]
  have : Subsingleton ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (Frame q k)))).homology (j+1)) :=
    ⟨fun a b => by rw [hz a,hz b]⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem frame_pathConnected (q k : ℕ) (h : k<q) : PathConnectedSpace (Frame q k) := by
  obtain ⟨ρ,hρ⟩ := exists_frame_retraction q k
  let A₀ : Matrix (Fin q) (Fin k) ℝ := Matrix.of fun i j => if i=Fin.castLE h.le j then 1 else 0
  have hA₀ : A₀ᵀ*A₀=1 := by
    ext a b
    simp only [Matrix.mul_apply,Matrix.transpose_apply,A₀,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.one_apply,Fin.castLE_inj]
  refine ⟨⟨⟨A₀,hA₀⟩⟩,fun A A' => ?_⟩
  let E (B : Frame q k) : Fin q → Fin k → ℝ := (frameInclusion q k B).val
  obtain ⟨B,hB⟩ := exists_generic_matrix 0 q k (by omega) (fun b : Bool => fun _ => E (cond b A A'))
    (fun _ => contDiff_const)
  have hBU : B∈InjectiveMatrices q k := by
    have h₁ := hB true 0 1 ⟨one_pos,le_rfl⟩
    rwa [sub_self,zero_smul,zero_add,one_smul] at h₁
  have hj (b : Bool) : JoinedIn (InjectiveMatrices q k) (E (cond b A A')) B := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.lt_or_eq with ht' | ht'
    · exact hB b 0 t ⟨ht',ht.2⟩
    · change (1-t) • E (cond b A A')+t • B∈InjectiveMatrices q k
      rw [←ht',sub_zero,one_smul,zero_smul,add_zero]
      exact (frameInclusion q k (cond b A A')).property
  have h₁ := (hj true).trans (hj false).symm
  have h₂ := h₁.joined_subtype.map ρ.continuous
  change Joined (ρ (frameInclusion q k A)) (ρ (frameInclusion q k A')) at h₂
  rwa [hρ,hρ] at h₂

end Novikov.PontryaginDef
