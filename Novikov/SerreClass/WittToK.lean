module

public import Novikov.SerreClass.VectorK
public import Novikov.WittProjection

@[expose] public section

noncomputable section

open Matrix Set Function
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Novikov.Serre.VectorK

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def ofIndex (P : C(X, Matrix ι ι ℂ)) (hi : ∀ x, P x * P x = P x) (hh : ∀ x, (P x)ᴴ = P x) :
    Bundle X where
  n := Fintype.card ι
  proj := ⟨fun x => reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (P x),
    P.continuous.matrix_submatrix _ _⟩
  idem x := by
    change reindex _ _ (P x) * reindex _ _ (P x) = reindex _ _ (P x)
    rw [reindex_apply,submatrix_mul_equiv,hi]
  herm x := by
    change (reindex _ _ (P x))ᴴ = reindex _ _ (P x)
    rw [conjTranspose_reindex,hh]

omit [CompactSpace X] [DecidableEq ι] [DecidableEq κ] in
theorem ofIndex_equivalent {P : C(X, Matrix ι ι ℂ)} {Q : C(X, Matrix κ κ ℂ)} {hi hh hi' hh'}
    (v : C(X, Matrix κ ι ℂ)) (h : ∀ x, (v x)ᴴ * v x = P x ∧ v x * (v x)ᴴ = Q x) :
    Equivalent (ofIndex P hi hh) (ofIndex Q hi' hh') := by
  have key : ∀ x, (reindex (Fintype.equivFin κ) (Fintype.equivFin ι) (v x))ᴴ *
        reindex (Fintype.equivFin κ) (Fintype.equivFin ι) (v x) =
          reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (P x) ∧
      reindex (Fintype.equivFin κ) (Fintype.equivFin ι) (v x) *
        (reindex (Fintype.equivFin κ) (Fintype.equivFin ι) (v x))ᴴ =
          reindex (Fintype.equivFin κ) (Fintype.equivFin κ) (Q x) := by
    intro x
    rw [conjTranspose_reindex]
    simp only [reindex_apply,submatrix_mul_equiv,(h x).1,(h x).2,and_self]
  exact ⟨⟨fun x => reindex (Fintype.equivFin κ) (Fintype.equivFin ι) (v x),
    v.continuous.matrix_submatrix _ _⟩,key⟩

def ramp (ε t : ℝ) : ℝ := max 0 (min 1 (t/ε))

theorem continuous_ramp (ε : ℝ) : Continuous (ramp ε) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const ε))

theorem ramp_of_ge {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : ramp ε t = 1 := by
  have : 1 ≤ t/ε := (one_le_div hε).mpr h
  rw [ramp,min_eq_left this,max_eq_right zero_le_one]

theorem ramp_of_nonpos {ε t : ℝ} (hε : 0 < ε) (h : t ≤ 0) : ramp ε t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h hε.le))

def Gapped (ε : ℝ) (G : C(X, Matrix ι ι ℂ)) : Prop :=
  ∀ x, ∀ t ∈ spectrum ℝ (G x), t = 0 ∨ ε ≤ |t|

structure Regular (G H : C(X, Matrix ι ι ℂ)) : Prop where
  self : ∀ x, IsSelfAdjoint (G x)
  quasi : ∀ x, G x * H x * G x = G x

def gap (H : C(X, Matrix ι ι ℂ)) : ℝ := (‖H‖+1)⁻¹

theorem gap_pos (H : C(X, Matrix ι ι ℂ)) : 0 < gap H :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)

theorem gapped_of_regular {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) : Gapped (gap H) G := by
  intro x t hx
  by_cases t0 : t = 0
  · exact Or.inl t0
  refine Or.inr ?_
  set g := toEuclideanCLM (𝕜 := ℂ) (G x) with hg
  set h := toEuclideanCLM (𝕜 := ℂ) (H x) with hh
  have quasi : g * h * g = g := by
    rw [hg,hh,← map_mul,← map_mul]
    exact congrArg _ (r.quasi x)
  have self : IsSelfAdjoint g := by
    change star g = g
    rw [hg,← map_star,(r.self x).star_eq]
  have eigen : ∃ v : EuclideanSpace ℂ ι, v ≠ 0 ∧ g v = (t:ℂ) • v := by
    have nu : ¬IsUnit (algebraMap ℝ (Matrix ι ι ℂ) t - G x) := hx
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,← exists_mulVec_eq_zero_iff] at nu
    obtain ⟨v,v0,hv⟩ := nu
    refine ⟨WithLp.toLp 2 v,fun c => v0 (congrArg WithLp.ofLp c),?_⟩
    have e : algebraMap ℝ (Matrix ι ι ℂ) t = (t:ℂ) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (Complex.coe_smul t (1 : Matrix ι ι ℂ)).symm
    rw [e,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hv
    rw [hg,toEuclideanCLM_toLp,← hv]
    rfl
  obtain ⟨v,v0,ev⟩ := eigen
  have tc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t0
  have fix : g (h v) = v := by
    have e := DFunLike.congr_fun quasi v
    change g (h (g v)) = g v at e
    rw [ev,map_smul,map_smul] at e
    exact smul_right_injective _ tc e
  have key : inner ℂ v v = (t:ℂ) * inner ℂ (h v) v := by
    calc inner ℂ v v = inner ℂ (g (h v)) v := by rw [fix]
      _ = inner ℂ (h v) (g v) := self.isSymmetric (h v) v
      _ = inner ℂ (h v) ((t:ℂ) • v) := by rw [ev]
      _ = (t:ℂ) * inner ℂ (h v) v := inner_smul_right _ _ _
  have bound : ‖v‖^2 ≤ |t| * (‖H‖ * ‖v‖^2) := by
    have e := congrArg norm key
    rw [inner_self_eq_norm_sq_to_K,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs] at e
    have n1 : ‖((‖v‖ : ℝ) : ℂ)‖ = ‖v‖ := by
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    change ‖((‖v‖ : ℝ) : ℂ)‖^2 = _ at e
    rw [n1] at e
    have hn : ‖h‖ ≤ ‖H‖ := by
      change ‖H x‖ ≤ ‖H‖
      exact H.norm_coe_le_norm x
    have c : ‖inner ℂ (h v) v‖ ≤ ‖H‖ * ‖v‖^2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (h.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      nlinarith [norm_nonneg v,mul_le_mul_of_nonneg_right this (norm_nonneg v)]
    exact e.le.trans (mul_le_mul_of_nonneg_left c (abs_nonneg _))
  have vp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr v0) 2
  have one : 1 ≤ |t| * ‖H‖ := by
    refine le_of_mul_le_mul_right ?_ vp
    rw [one_mul,mul_assoc]
    exact bound
  rw [gap,inv_le_iff_one_le_mul₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)]
  nlinarith [abs_nonneg t]

theorem continuous_cfc_family {G : C(X, Matrix ι ι ℂ)} (hG : ∀ x, IsSelfAdjoint (G x))
    (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun x => cfc f (G x) := by
  refine Continuous.cfc' (s := Metric.closedBall (0:ℝ) (‖G‖ * ‖(1 : Matrix ι ι ℂ)‖))
    (isCompact_closedBall _ _) f G.continuous (fun x => ?_) hf.continuousOn hG
  refine (spectrum.subset_closedBall_norm_mul (G x)).trans (Metric.closedBall_subset_closedBall ?_)
  exact mul_le_mul_of_nonneg_right (G.norm_coe_le_norm x) (norm_nonneg _)

def posProj (G H : C(X, Matrix ι ι ℂ)) (hG : ∀ x, IsSelfAdjoint (G x)) : C(X, Matrix ι ι ℂ) :=
  ⟨fun x => cfc (ramp (gap H)) (G x),continuous_cfc_family hG _ (continuous_ramp _)⟩

omit [CompactSpace X] in
theorem ramp_value {G : C(X, Matrix ι ι ℂ)} {δ : ℝ} (hδ : 0 < δ)
    (h : Gapped δ G) (x : X) {t : ℝ} (ht : t ∈ spectrum ℝ (G x)) :
    ramp δ t = 0 ∧ t ≤ 0 ∨ ramp δ t = 1 ∧ δ ≤ t := by
  rcases le_or_gt t 0 with c | c
  · exact Or.inl ⟨ramp_of_nonpos hδ c,c⟩
  have b : δ ≤ t := by
    rcases h x t ht with e | e
    · exact absurd e c.ne'
    · rwa [abs_of_pos c] at e
  exact Or.inr ⟨ramp_of_ge hδ b,b⟩

theorem posProj_eq {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) {δ : ℝ} (hδ : 0 < δ)
    (h : Gapped δ G) (x : X) : posProj G H r.self x = cfc (ramp δ) (G x) := by
  refine cfc_congr fun t ht => ?_
  rcases ramp_value (gap_pos H) (gapped_of_regular r) x ht with ⟨a,c⟩ | ⟨a,c⟩
  · rw [a,ramp_of_nonpos hδ c]
  have pos : 0 < t := lt_of_lt_of_le (gap_pos H) c
  rcases h x t ht with e | e
  · exact absurd e pos.ne'
  · rw [a,ramp_of_ge hδ (by rwa [abs_of_pos pos] at e)]

theorem posProj_idem {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) (x : X) :
    posProj G H r.self x * posProj G H r.self x = posProj G H r.self x := by
  change cfc (ramp (gap H)) (G x) * cfc (ramp (gap H)) (G x) = cfc (ramp (gap H)) (G x)
  have c := (continuous_ramp (gap H)).continuousOn (s := spectrum ℝ (G x))
  rw [← cfc_mul _ _ (G x) c c]
  refine cfc_congr fun t ht => ?_
  rcases ramp_value (gap_pos H) (gapped_of_regular r) x ht with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [a]

theorem posProj_self (G H : C(X, Matrix ι ι ℂ)) (hG : ∀ x, IsSelfAdjoint (G x)) (x : X) :
    (posProj G H hG x)ᴴ = posProj G H hG x :=
  (cfc_predicate (ramp (gap H)) (G x) : IsSelfAdjoint (cfc (ramp (gap H)) (G x))).star_eq

def posBundle {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) : Bundle X :=
  ofIndex (posProj G H r.self) (posProj_idem r) (posProj_self G H r.self)

theorem positive_part {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) (x : X) :
    (gap H) • posProj G H r.self x ≤ G x * posProj G H r.self x ∧
      G x - G x * posProj G H r.self x ≤ 0 := by
  have gx : IsSelfAdjoint (G x) := r.self x
  have e : posProj G H r.self x = cfc (ramp (gap H)) (G x) := rfl
  have val := fun t (ht : t ∈ spectrum ℝ (G x)) =>
    ramp_value (gap_pos H) (gapped_of_regular r) x ht
  have c : ContinuousOn (ramp (gap H)) (spectrum ℝ (G x)) := (continuous_ramp _).continuousOn
  have i : ContinuousOn (fun t : ℝ => t) (spectrum ℝ (G x)) := continuousOn_id
  have m : G x * posProj G H r.self x = cfc (fun t => t * ramp (gap H) t) (G x) := by
    rw [e,cfc_mul _ _ (G x) i c,cfc_id' ℝ (G x) gx]
  have s : (gap H) • posProj G H r.self x = cfc (fun t => gap H * ramp (gap H) t) (G x) := by
    rw [e,cfc_const_mul _ _ (G x) c]
  constructor
  · rw [m,s]
    refine cfc_mono (fun t ht => ?_) (continuousOn_const.mul c) (i.mul c)
    rcases val t ht with ⟨v,_⟩ | ⟨v,a⟩
    · simp [v]
    · simpa [v] using a
  · have d : G x - G x * posProj G H r.self x = cfc (fun t => t - t * ramp (gap H) t) (G x) := by
      rw [cfc_sub (a := G x) (f := fun t : ℝ => t) (g := fun t => t * ramp (gap H) t)
        (hf := i) (hg := i.mul c),cfc_id' ℝ (G x) gx,m]
    rw [d]
    refine cfc_nonpos _ _ fun t ht => ?_
    rcases val t ht with ⟨v,a⟩ | ⟨v,_⟩
    · simpa [v] using a
    · simp [v]

theorem injective_of_isometric {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
    (r : Regular G H) (r' : Regular G' H') (F : C(X, Matrix κ ι ℂ))
    (hF : ∀ x, (F x)ᴴ * G' x * F x = G x) (x : X) (w : ι → ℂ)
    (hw : posProj G H r.self x *ᵥ w = w)
    (h0 : posProj G' H' r'.self x *ᵥ (F x *ᵥ w) = 0) : w = 0 := by
  have pos := (positive_part r x).1
  have neg := (positive_part r' x).2
  rw [Matrix.le_iff] at pos neg
  set u := F x *ᵥ w with hu
  have a := pos.dotProduct_mulVec_nonneg w
  have b := neg.dotProduct_mulVec_nonneg u
  have ea : (G x * posProj G H r.self x - gap H • posProj G H r.self x) *ᵥ w =
      G x *ᵥ w - gap H • w := by
    rw [sub_mulVec,← mulVec_mulVec,smul_mulVec,hw]
  have eb : (0 - (G' x - G' x * posProj G' H' r'.self x)) *ᵥ u = -(G' x *ᵥ u) := by
    rw [zero_sub,neg_mulVec,sub_mulVec,← mulVec_mulVec,h0,mulVec_zero,sub_zero]
  rw [ea,dotProduct_sub,dotProduct_smul] at a
  rw [eb,dotProduct_neg] at b
  have same : star w ⬝ᵥ (G x *ᵥ w) = star u ⬝ᵥ (G' x *ᵥ u) := by
    rw [hu,← hF x,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec]
  rw [same] at a
  have le : gap H • (star w ⬝ᵥ w) ≤ 0 := by
    have c : star u ⬝ᵥ (G' x *ᵥ u) ≤ 0 := neg_nonneg.mp b
    exact (sub_nonneg.mp a).trans c
  have nn : 0 ≤ star w ⬝ᵥ w := dotProduct_star_self_nonneg w
  have z : star w ⬝ᵥ w = 0 := by
    refine le_antisymm ?_ nn
    have := smul_le_smul_of_nonneg_left le (inv_nonneg.mpr (gap_pos H).le)
    rwa [smul_smul,inv_mul_cancel₀ (gap_pos H).ne',one_smul,smul_zero] at this
  exact dotProduct_star_self_eq_zero.mp z

omit [DecidableEq κ] in
theorem trace_idempotent (P : Matrix ι ι ℂ) (h : P * P = P) :
    P.trace = (Module.finrank ℂ (LinearMap.range (toLin' P)) : ℂ) := by
  have idem : IsIdempotentElem (toLin' P) := by
    change toLin' P * toLin' P = toLin' P
    rw [Module.End.mul_eq_comp,← toLin'_mul,h]
  have proj := LinearMap.isProj_range_iff_isIdempotentElem (toLin' P) |>.mpr idem
  rw [← proj.trace,trace_toLin'_eq]

theorem trace_le_of_isometric {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
    (r : Regular G H) (r' : Regular G' H') (F : C(X, Matrix κ ι ℂ))
    (hF : ∀ x, (F x)ᴴ * G' x * F x = G x) (x : X) :
    Module.finrank ℂ (LinearMap.range (toLin' (posProj G H r.self x))) ≤
      Module.finrank ℂ (LinearMap.range (toLin' (posProj G' H' r'.self x))) := by
  set P := posProj G H r.self x with hP
  set Q := posProj G' H' r'.self x with hQ
  let f : LinearMap.range (toLin' P) →ₗ[ℂ] LinearMap.range (toLin' Q) :=
    LinearMap.codRestrict _ ((toLin' (Q * F x)).domRestrict (LinearMap.range (toLin' P)))
      (fun w => ⟨F x *ᵥ w.1,by
        rw [LinearMap.domRestrict_apply,toLin'_apply,toLin'_apply,mulVec_mulVec]⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun w hw => Subtype.ext ?_)
  obtain ⟨z,hz⟩ := w.2
  have fix : P *ᵥ w.1 = w.1 := by
    rw [← hz,toLin'_apply,mulVec_mulVec,posProj_idem r]
  have zero : Q *ᵥ (F x *ᵥ w.1) = 0 := by
    have := congrArg Subtype.val hw
    change toLin' (Q * F x) w.1 = 0 at this
    rwa [toLin'_apply,← mulVec_mulVec] at this
  exact injective_of_isometric r r' F hF x w.1 fix zero

theorem equivalent_of_isometric {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
    (r : Regular G H) (r' : Regular G' H') (F : C(X, Matrix κ ι ℂ)) (F' : C(X, Matrix ι κ ℂ))
    (hF : ∀ x, (F x)ᴴ * G' x * F x = G x) (hF' : ∀ x, (F' x)ᴴ * G x * F' x = G' x) :
    Equivalent (posBundle r) (posBundle r') := by
  let P := posProj G H r.self
  let Q := posProj G' H' r'.self
  have Pi_ : ∀ x, P x * P x = P x := posProj_idem r
  have Qi : ∀ x, Q x * Q x = Q x := posProj_idem r'
  have Ph : ∀ x, (P x)ᴴ = P x := posProj_self G H r.self
  have Qh : ∀ x, (Q x)ᴴ = Q x := posProj_self G' H' r'.self
  let v : C(X, Matrix κ ι ℂ) :=
    ⟨fun x => Q x * F x * P x,(Q.continuous.matrix_mul F.continuous).matrix_mul P.continuous⟩
  have vP : ∀ x, v x * P x = v x := fun x => by
    change Q x * F x * P x * P x = Q x * F x * P x
    rw [Matrix.mul_assoc _ (P x),Pi_]
  have Qv : ∀ x, Q x * v x = v x := fun x => by
    change Q x * (Q x * F x * P x) = Q x * F x * P x
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Qi]
  have Pv : ∀ x, P x * (v x)ᴴ = (v x)ᴴ := fun x => by
    have := congrArg conjTranspose (vP x)
    rwa [conjTranspose_mul,Ph] at this
  let h : C(X, Matrix ι ι ℂ) := ⟨fun x => (v x)ᴴ * v x + (1 - P x),
    (v.continuous.matrix_conjTranspose.matrix_mul v.continuous).add
      (continuous_const.sub P.continuous)⟩
  have hPD : ∀ x, (h x).PosDef := by
    intro x
    have comp : (1 - P x)ᴴ * (1 - P x) = 1 - P x := by
      rw [conjTranspose_sub,conjTranspose_one,Ph,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
        Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Pi_,sub_self,sub_zero]
    have e : h x = (v x)ᴴ * v x + (1 - P x)ᴴ * (1 - P x) := by
      rw [comp]
      rfl
    have psd : (h x).PosSemidef := by
      rw [e]
      exact (posSemidef_conjTranspose_mul_self _).add (posSemidef_conjTranspose_mul_self _)
    refine psd.posDef_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp ?_)
    intro a b hab
    rw [← sub_eq_zero]
    set w := a - b with hw
    have zero : h x *ᵥ w = 0 := by rw [hw,mulVec_sub,hab,sub_self]
    have q : star w ⬝ᵥ (h x *ᵥ w) = 0 := by rw [zero,dotProduct_zero]
    have split : star w ⬝ᵥ (h x *ᵥ w) = star (v x *ᵥ w) ⬝ᵥ (v x *ᵥ w) +
        star ((1 - P x) *ᵥ w) ⬝ᵥ ((1 - P x) *ᵥ w) := by
      rw [e,add_mulVec,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,
        dotProduct_mulVec _ (v x)ᴴ,dotProduct_mulVec _ (1 - P x)ᴴ,← star_mulVec,← star_mulVec]
    rw [split] at q
    obtain ⟨q1,q2⟩ := (add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _)
      (dotProduct_star_self_nonneg _)).mp q
    have vw : v x *ᵥ w = 0 := dotProduct_star_self_eq_zero.mp q1
    have Pw : P x *ᵥ w = w := by
      have := dotProduct_star_self_eq_zero.mp q2
      rw [sub_mulVec,one_mulVec,sub_eq_zero] at this
      exact this.symm
    refine injective_of_isometric r r' F hF x w Pw ?_
    change (Q x * F x * P x) *ᵥ w = 0 at vw
    rwa [← mulVec_mulVec,Pw,← mulVec_mulVec] at vw
  have unit : ∀ x, IsUnit (h x) := fun x => (hPD x).isUnit
  have inv : Continuous fun x => Ring.inverse (h x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 := NormedRing.inverse_continuousAt (unit x).unit
    rw [(unit x).unit_spec] at h1
    exact ContinuousAt.comp (g := Ring.inverse) (f := fun y => h y) h1 h.continuous.continuousAt
  let k : C(X, Matrix ι ι ℂ) := ⟨_,inv⟩
  let δ : ℝ := (‖k‖ * ‖(1 : Matrix ι ι ℂ)‖ + 1)⁻¹
  have δpos : 0 < δ := inv_pos.mpr
    (add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) one_pos)
  have low : ∀ x, ∀ t ∈ spectrum ℝ (h x), δ ≤ t := by
    intro x t ht
    have tpos : 0 < t := by
      have := (hPD x).isHermitian
      obtain ⟨i,rfl⟩ := this.spectrum_real_eq_range_eigenvalues ▸ ht
      exact (hPD x).eigenvalues_pos i
    have mem : t⁻¹ ∈ spectrum ℝ (k x) := by
      have e : k x = ↑((unit x).unit)⁻¹ := by
        change Ring.inverse (h x) = _
        rw [← Ring.inverse_unit,(unit x).unit_spec]
      rw [e]
      have := (spectrum.inv_mem_iff (R := ℝ) (A := Matrix ι ι ℂ) (r := Units.mk0 t tpos.ne')
        (a := (unit x).unit)).mp (by rwa [Units.val_mk0,(unit x).unit_spec])
      simpa using this
    have bound := spectrum.norm_le_norm_mul_of_mem mem
    rw [Real.norm_of_nonneg (inv_nonneg.mpr tpos.le)] at bound
    have le : t⁻¹ ≤ ‖k‖ * ‖(1 : Matrix ι ι ℂ)‖ :=
      bound.trans (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg _))
    exact inv_le_of_inv_le₀ tpos (le.trans (le_add_of_nonneg_right zero_le_one))
  let root : ℝ → ℝ := fun t => (Real.sqrt (max δ t))⁻¹
  have croot : Continuous root :=
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀ fun t =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le δpos (le_max_left _ _))).ne'
  have hs : ∀ x, IsSelfAdjoint (h x) := fun x => (hPD x).isHermitian
  have cR := continuous_cfc_family hs root croot
  let R : C(X, Matrix ι ι ℂ) := ⟨_,cR⟩
  have Rh : ∀ x, (R x)ᴴ = R x := fun x =>
    (cfc_predicate root (h x) : IsSelfAdjoint (cfc root (h x))).star_eq
  have RhR : ∀ x, R x * h x * R x = 1 := by
    intro x
    change cfc root (h x) * h x * cfc root (h x) = 1
    have c : ContinuousOn root (spectrum ℝ (h x)) := croot.continuousOn
    have i : ContinuousOn (fun t : ℝ => t) (spectrum ℝ (h x)) := continuousOn_id
    conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ (h x) (hs x)]
    rw [← cfc_mul root (fun t => t) (h x) c i,
      ← cfc_mul (fun t => root t * t) root (h x) (c.mul i) c,← cfc_one ℝ (h x) (hs x)]
    refine cfc_congr fun t ht => ?_
    have a := low x t ht
    have tpos := lt_of_lt_of_le δpos a
    have sq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr tpos).ne'
    change (Real.sqrt (max δ t))⁻¹ * t * (Real.sqrt (max δ t))⁻¹ = 1
    rw [max_eq_right a]
    field_simp
    rw [Real.sq_sqrt tpos.le]
  have hP : ∀ x, h x * P x = P x * h x := by
    intro x
    change ((v x)ᴴ * v x + (1 - P x)) * P x = P x * ((v x)ᴴ * v x + (1 - P x))
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,vP,← Matrix.mul_assoc (P x),Pv,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  have RP : ∀ x, R x * P x = P x * R x := fun x =>
    (Commute.cfc_real (show Commute (h x) (P x) from hP x) root).eq
  have Rh' : ∀ x, R x * h x = h x * R x := fun x =>
    (Commute.cfc_real (Commute.refl (h x)) root).eq
  have comp : ∀ x, h x * (1 - P x) = 1 - P x := by
    intro x
    change ((v x)ᴴ * v x + (1 - P x)) * (1 - P x) = 1 - P x
    have a : v x * (1 - P x) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,vP,sub_self]
    have b : (1 - P x) * (1 - P x) = 1 - P x := by
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
        Matrix.one_mul,Pi_,sub_self,sub_zero]
    rw [Matrix.add_mul,Matrix.mul_assoc,a,Matrix.mul_zero,zero_add,b]
  have RR : ∀ x, R x * R x * (1 - P x) = 1 - P x := by
    intro x
    have one : R x * R x * h x = 1 := by
      rw [Matrix.mul_assoc,Rh',← Matrix.mul_assoc,RhR]
    conv_lhs => arg 2; rw [← comp x]
    rw [← Matrix.mul_assoc,one,Matrix.one_mul]
  let u : C(X, Matrix κ ι ℂ) := ⟨fun x => v x * R x,v.continuous.matrix_mul R.continuous⟩
  have uu : ∀ x, (u x)ᴴ * u x = P x := by
    intro x
    change (v x * R x)ᴴ * (v x * R x) = P x
    have vv : (v x)ᴴ * v x = h x - (1 - P x) := by
      change _ = (v x)ᴴ * v x + (1 - P x) - (1 - P x)
      rw [add_sub_cancel_right]
    have cm : R x * (1 - P x) = (1 - P x) * R x := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,RP]
    rw [conjTranspose_mul,Rh,Matrix.mul_assoc,← Matrix.mul_assoc (v x)ᴴ,vv,← Matrix.mul_assoc,
      Matrix.mul_sub,Matrix.sub_mul,RhR,cm,Matrix.mul_assoc]
    have : (1 - P x) * (R x * R x) = 1 - P x := by
      rw [← Matrix.mul_assoc,← cm,Matrix.mul_assoc,← cm,← Matrix.mul_assoc,RR]
    rw [this,sub_sub_cancel]
  have uu' : ∀ x, u x * (u x)ᴴ = Q x := by
    intro x
    set W := u x * (u x)ᴴ with hW
    have uP : u x * P x = u x := isometry_mul_proj (uu x) (Pi_ x) (Ph x)
    have Wi : W * W = W := by
      rw [hW,Matrix.mul_assoc,← Matrix.mul_assoc (u x)ᴴ,uu,← Matrix.mul_assoc,uP]
    have Wh : Wᴴ = W := by rw [hW,conjTranspose_mul,conjTranspose_conjTranspose]
    have QW : Q x * W = W := by
      rw [hW,← Matrix.mul_assoc]
      congr 1
      change Q x * (v x * R x) = v x * R x
      rw [← Matrix.mul_assoc,Qv]
    have WQ : W * Q x = W := by
      have := congrArg conjTranspose QW
      rwa [conjTranspose_mul,Wh,Qh] at this
    have tr : W.trace = (Q x).trace := by
      rw [hW,trace_mul_comm,uu,trace_idempotent _ (Pi_ x),trace_idempotent _ (Qi x)]
      exact congrArg _ (le_antisymm (trace_le_of_isometric r r' F hF x)
        (trace_le_of_isometric r' r F' hF' x))
    have z : (Q x - W)ᴴ * (Q x - W) = Q x - W := by
      rw [conjTranspose_sub,Qh,Wh,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Qi,QW,WQ,Wi,
        sub_self,sub_zero]
    have zt : ((Q x - W)ᴴ * (Q x - W)).trace = 0 := by rw [z,trace_sub,tr,sub_self]
    exact (sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp zt)).symm
  exact ofIndex_equivalent u fun x => ⟨uu x,uu' x⟩

omit [CompactSpace X] [DecidableEq ι] in
theorem Regular.neg {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) : Regular (-G) (-H) where
  self x := (r.self x).neg
  quasi x := by
    change -G x * -H x * -G x = -G x
    rw [neg_mul_neg,mul_neg,r.quasi]

def signature {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) : K X :=
  cls (posBundle r) - cls (posBundle r.neg)

theorem signature_isometric {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
    (r : Regular G H) (r' : Regular G' H') (F : C(X, Matrix κ ι ℂ)) (F' : C(X, Matrix ι κ ℂ))
    (hF : ∀ x, (F x)ᴴ * G' x * F x = G x) (hF' : ∀ x, (F' x)ᴴ * G x * F' x = G' x) :
    signature r = signature r' := by
  have neg : ∀ x, (F x)ᴴ * (-G') x * F x = (-G) x := fun x => by
    change (F x)ᴴ * -G' x * F x = -G x
    rw [Matrix.mul_neg,Matrix.neg_mul,hF]
  have neg' : ∀ x, (F' x)ᴴ * (-G) x * F' x = (-G') x := fun x => by
    change (F' x)ᴴ * -G x * F' x = -G' x
    rw [Matrix.mul_neg,Matrix.neg_mul,hF']
  have a := equivalent_of_isometric r r' F F' hF hF'
  have b := equivalent_of_isometric r.neg r'.neg F F' neg neg'
  have ea : (Quotient.mk _ (posBundle r) : Classes X) = Quotient.mk _ (posBundle r') :=
    Quotient.sound a
  have eb : (Quotient.mk _ (posBundle r.neg) : Classes X) = Quotient.mk _ (posBundle r'.neg) :=
    Quotient.sound b
  unfold signature cls
  rw [ea,eb]

end Novikov.Serre.VectorK
