module

public import Novikov.StableSmoothing.GermHomotopy
public import Novikov.Microbundle.Kister
public import Novikov.StableHomeomorphism.Kirby

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology Convexity Metric Function
open scoped Simplicial unitInterval

namespace Novikov.StableSmoothing

variable {n : ℕ}

def familyGerm {P : Type} [TopologicalSpace P] (F : Kister.Family n P) :
    FiberGermRepresentative P (Fin n → ℝ) where
  coordinates :=
    { toFun := fun z => (z.1,F z.1 z.2)
      invFun := fun z => (z.1,F.inv z.1 z.2)
      source := univ
      target := F.graph
      map_source' := fun z _ => mem_range_self z.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => Prod.ext rfl (F.inv_apply z.1 z.2)
      right_inv' := fun _ hz => Prod.ext rfl (F.apply_inv hz)
      open_source := isOpen_univ
      open_target := F.isOpen_graph
      continuousOn_toFun := (continuous_fst.prodMk F.continuous_uncurry).continuousOn
      continuousOn_invFun := continuous_fst.continuousOn.prodMk F.continuousOn_inv }
  zero_mem _ := mem_univ _
  zero_apply z := Prod.ext rfl (F.map_zero z)
  projection_eq _ _ := rfl

def pathFamily (γ : C(I,Kister.Embeddings n)) : Kister.Family n (I × SimplexWeight ⦋0⦌) where
  toFun z v := (γ z.1).1 v
  continuous_uncurry := continuous_eval.comp
    ((continuous_subtype_val.comp (γ.continuous.comp (continuous_fst.comp continuous_fst))).prodMk
      continuous_snd)
  injective z := (γ z.1).2.1
  map_zero z := (γ z.1).2.2

def embeddingGerm (g : Kister.Embeddings n) : FiberGerm (SimplexWeight ⦋0⦌) (Fin n → ℝ) :=
  FiberGerm.mk (familyGerm (⟨fun _ v => g.1 v,g.1.continuous.comp continuous_snd,fun _ => g.2.1,
    fun _ => g.2.2⟩ : Kister.Family n (SimplexWeight ⦋0⦌)))

def HomeomorphIsotopic (φ ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) : Prop :=
  ∃ Φ : C(I × (Fin n → ℝ),Fin n → ℝ), ∃ Ψ : C(I × (Fin n → ℝ),Fin n → ℝ),
    (∀ t v, Ψ (t,Φ (t,v)) = v) ∧ (∀ t v, Φ (t,Ψ (t,v)) = v) ∧ (∀ v, Φ (0,v) = φ v) ∧
      ∀ v, Φ (1,v) = ψ v

theorem HomeomorphIsotopic.refl (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) : HomeomorphIsotopic φ φ :=
  ⟨⟨fun z => φ z.2,φ.continuous.comp continuous_snd⟩,
    ⟨fun z => φ.symm z.2,φ.symm.continuous.comp continuous_snd⟩,
    fun _ v => φ.symm_apply_apply v,fun _ v => φ.apply_symm_apply v,fun _ => rfl,fun _ => rfl⟩

theorem HomeomorphIsotopic.symm {φ ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (h : HomeomorphIsotopic φ ψ) :
    HomeomorphIsotopic ψ φ := by
  obtain ⟨Φ,Ψ,h1,h2,h0,h3⟩ := h
  let r : C(I × (Fin n → ℝ),I × (Fin n → ℝ)) :=
    ⟨fun z => (unitInterval.symm z.1,z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨Φ.comp r,Ψ.comp r,fun t v => h1 _ v,fun t v => h2 _ v,fun v => ?_,fun v => ?_⟩
  · change Φ (unitInterval.symm 0,v) = ψ v
    rw [unitInterval.symm_zero,h3]
  · change Φ (unitInterval.symm 1,v) = φ v
    rw [unitInterval.symm_one,h0]

theorem HomeomorphIsotopic.mul {φ ψ φ' ψ' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (h : HomeomorphIsotopic φ ψ) (h' : HomeomorphIsotopic φ' ψ') :
    HomeomorphIsotopic (φ * φ') (ψ * ψ') := by
  obtain ⟨Φ,Ψ,h1,h2,h0,h3⟩ := h
  obtain ⟨Φ',Ψ',h1',h2',h0',h3'⟩ := h'
  let c (Θ : C(I × (Fin n → ℝ),Fin n → ℝ)) : C(I × (Fin n → ℝ),I × (Fin n → ℝ)) :=
    ⟨fun z => (z.1,Θ z),continuous_fst.prodMk Θ.continuous⟩
  refine ⟨Φ.comp (c Φ'),Ψ'.comp (c Ψ),fun t v => ?_,fun t v => ?_,fun v => ?_,fun v => ?_⟩
  · change Ψ' (t,Ψ (t,Φ (t,Φ' (t,v)))) = v
    rw [h1,h1']
  · change Φ (t,Φ' (t,Ψ' (t,Ψ (t,v)))) = v
    rw [h2',h2]
  · change Φ (0,Φ' (0,v)) = φ (φ' v)
    rw [h0',h0]
  · change Φ (1,Φ' (1,v)) = ψ (ψ' v)
    rw [h3',h3]

theorem HomeomorphIsotopic.trans {φ ψ χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (h : HomeomorphIsotopic φ ψ) (h' : HomeomorphIsotopic ψ χ) : HomeomorphIsotopic φ χ := by
  obtain ⟨Φ,Ψ,h1,h2,h0,h3⟩ := h
  obtain ⟨Φ',Ψ',h1',h2',h0',h3'⟩ := h'
  let a : C(I × (Fin n → ℝ),I × (Fin n → ℝ)) :=
    ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ)),z.2),
      (continuous_projIcc.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd⟩
  let b : C(I × (Fin n → ℝ),I × (Fin n → ℝ)) :=
    ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ) - 1),z.2),
      (continuous_projIcc.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd⟩
  have hc : Continuous fun z : I × (Fin n → ℝ) => (z.1:ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ha1 (z : I × (Fin n → ℝ)) (hz : (z.1:ℝ) = 1/2) : (a z).1 = 1 := by
    change projIcc 0 1 zero_le_one (2 * (z.1:ℝ)) = 1
    rw [hz]
    norm_num [projIcc_of_right_le]
  have hb0 (z : I × (Fin n → ℝ)) (hz : (z.1:ℝ) = 1/2) : (b z).1 = 0 := by
    change projIcc 0 1 zero_le_one (2 * (z.1:ℝ) - 1) = 0
    rw [hz]
    norm_num [projIcc_of_le_left]
  have glueΦ (z : I × (Fin n → ℝ)) (hz : (z.1:ℝ) = 1/2) : Φ (a z) = Φ' (b z) := by
    rw [show a z = (1,z.2) from Prod.ext (ha1 z hz) rfl,
      show b z = (0,z.2) from Prod.ext (hb0 z hz) rfl,h3,h0']
  have glueΨ (z : I × (Fin n → ℝ)) (hz : (z.1:ℝ) = 1/2) : Ψ (a z) = Ψ' (b z) := by
    rw [show a z = (1,z.2) from Prod.ext (ha1 z hz) rfl,
      show b z = (0,z.2) from Prod.ext (hb0 z hz) rfl]
    have e : ψ (Ψ (1,z.2)) = z.2 := by rw [←h3,h2]
    have e' : ψ (Ψ' (0,z.2)) = z.2 := by rw [←h0',h2']
    exact ψ.injective (e.trans e'.symm)
  refine ⟨⟨fun z => if (z.1:ℝ) ≤ 1/2 then Φ (a z) else Φ' (b z),
      Continuous.if_le (Φ.continuous.comp a.continuous) (Φ'.continuous.comp b.continuous) hc
        continuous_const glueΦ⟩,
    ⟨fun z => if (z.1:ℝ) ≤ 1/2 then Ψ (a z) else Ψ' (b z),
      Continuous.if_le (Ψ.continuous.comp a.continuous) (Ψ'.continuous.comp b.continuous) hc
        continuous_const glueΨ⟩,fun t v => ?_,fun t v => ?_,fun v => ?_,fun v => ?_⟩
  · change (if (t:ℝ) ≤ 1/2 then Ψ (a (t,_)) else Ψ' (b (t,_))) = v
    change (if (t:ℝ) ≤ 1/2 then Ψ (a (t,if (t:ℝ) ≤ 1/2 then Φ (a (t,v)) else Φ' (b (t,v))))
      else Ψ' (b (t,if (t:ℝ) ≤ 1/2 then Φ (a (t,v)) else Φ' (b (t,v))))) = v
    split_ifs
    · exact h1 _ v
    · exact h1' _ v
  · change (if (t:ℝ) ≤ 1/2 then Φ (a (t,if (t:ℝ) ≤ 1/2 then Ψ (a (t,v)) else Ψ' (b (t,v))))
      else Φ' (b (t,if (t:ℝ) ≤ 1/2 then Ψ (a (t,v)) else Ψ' (b (t,v))))) = v
    split_ifs
    · exact h2 _ v
    · exact h2' _ v
  · change (if ((0:I):ℝ) ≤ 1/2 then Φ (a (0,v)) else Φ' (b (0,v))) = φ v
    rw [ite_eq_left (by norm_num),show a (0,v) = (0,v) from Prod.ext (by
      change projIcc 0 1 zero_le_one (2 * (0:ℝ)) = 0
      norm_num [projIcc_of_le_left]) rfl,h0]
  · change (if ((1:I):ℝ) ≤ 1/2 then Φ (a (1,v)) else Φ' (b (1,v))) = χ v
    rw [ite_eq_right (by norm_num),show b (1,v) = (1,v) from Prod.ext (by
      change projIcc 0 1 zero_le_one (2 * (1:ℝ) - 1) = 1
      norm_num [projIcc_of_right_le]) rfl,h3']

def isotopicToOne (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) where
  carrier := {φ | HomeomorphIsotopic φ 1}
  one_mem' := HomeomorphIsotopic.refl 1
  mul_mem' ha hb := by
    have h := ha.mul hb
    rwa [mul_one] at h
  inv_mem' {φ} h := by
    have h' := (HomeomorphIsotopic.refl φ⁻¹).mul h
    rw [inv_mul_cancel,mul_one] at h'
    exact h'.symm

theorem somewhereIdentity_subset_isotopicToOne (n : ℕ) :
    somewhereIdentityHomeomorphs (Fin n → ℝ) ⊆ isotopicToOne n := by
  rintro φ ⟨U,hU,⟨q,hq⟩,hφ⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU q hq
  let ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    ((Homeomorph.addRight q).trans φ).trans (Homeomorph.addRight (-q))
  have hψ (v) : ψ v = φ (v + q) + -q := rfl
  have hψs (v) : ψ.symm v = φ.symm (v + q) + -q := by
    refine ψ.injective ?_
    rw [ψ.apply_symm_apply,hψ,neg_add_cancel_right,φ.apply_symm_apply,add_neg_cancel_right]
  have hψ0 (v : Fin n → ℝ) (hv : ‖v‖ < ε) : ψ v = v := by
    have h : v + q ∈ U := hball (by rwa [mem_ball,dist_eq_norm,add_sub_cancel_right])
    rw [hψ,hφ h]
    exact add_neg_cancel_right v q
  have hψs0 (v : Fin n → ℝ) (hv : ‖v‖ < ε) : ψ.symm v = v :=
    ψ.injective (by rw [ψ.apply_symm_apply,hψ0 v hv])
  have h1 : HomeomorphIsotopic φ ψ := by
    let τ : C(I × (Fin n → ℝ),Fin n → ℝ) :=
      ⟨fun z => (z.1:ℝ) • q,(continuous_subtype_val.comp continuous_fst).smul continuous_const⟩
    refine ⟨⟨fun z => φ (z.2 + τ z) - τ z,
        (φ.continuous.comp (continuous_snd.add τ.continuous)).sub τ.continuous⟩,
      ⟨fun z => φ.symm (z.2 + τ z) - τ z,
        (φ.symm.continuous.comp (continuous_snd.add τ.continuous)).sub τ.continuous⟩,
      fun t v => ?_,fun t v => ?_,fun v => ?_,fun v => ?_⟩
    · change φ.symm (φ (v + (t:ℝ) • q) - (t:ℝ) • q + (t:ℝ) • q) - (t:ℝ) • q = v
      rw [sub_add_cancel,φ.symm_apply_apply,add_sub_cancel_right]
    · change φ (φ.symm (v + (t:ℝ) • q) - (t:ℝ) • q + (t:ℝ) • q) - (t:ℝ) • q = v
      rw [sub_add_cancel,φ.apply_symm_apply,add_sub_cancel_right]
    · change φ (v + (0:ℝ) • q) - (0:ℝ) • q = φ v
      rw [zero_smul,add_zero,sub_zero]
    · change φ (v + (1:ℝ) • q) - (1:ℝ) • q = ψ v
      rw [one_smul,hψ,sub_eq_add_neg]
  have h2 : HomeomorphIsotopic ψ 1 := by
    let A (θ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (z : I × (Fin n → ℝ)) : Fin n → ℝ :=
      if (z.1:ℝ) = 0 then z.2 else (z.1:ℝ)⁻¹ • θ ((z.1:ℝ) • z.2)
    have hA (θ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hθ : ∀ v, ‖v‖ < ε → θ v = v) :
        Continuous (A θ) := by
      have hsm : Continuous fun z : I × (Fin n → ℝ) => (z.1:ℝ) • z.2 :=
        (continuous_subtype_val.comp continuous_fst).smul continuous_snd
      have htriv (z : I × (Fin n → ℝ)) (hz : ‖(z.1:ℝ) • z.2‖ < ε) : A θ z = z.2 := by
        simp only [A]
        split_ifs with h
        · rfl
        · rw [hθ _ hz,inv_smul_smul₀ h]
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : (z.1:ℝ) = 0
      · have h0 : ‖(z.1:ℝ) • z.2‖ < ε := by rwa [hz,zero_smul,norm_zero]
        have he : A θ =ᶠ[𝓝 z] fun w => w.2 := by
          filter_upwards [(isOpen_lt hsm.norm continuous_const).mem_nhds h0] with w hw
          exact htriv w hw
        exact continuous_snd.continuousAt.congr he.symm
      · have he : A θ =ᶠ[𝓝 z] fun w => (w.1:ℝ)⁻¹ • θ ((w.1:ℝ) • w.2) := by
          have ho : IsOpen (Set.ofPred fun w : I × (Fin n → ℝ) => (w.1:ℝ) ≠ 0) :=
            isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const
          filter_upwards [ho.mem_nhds hz] with w hw
          exact ite_eq_right hw
        refine ContinuousAt.congr ?_ he.symm
        exact ((continuous_subtype_val.comp continuous_fst).continuousAt.inv₀ hz).smul
          (θ.continuous.comp hsm).continuousAt
    have hinv (θ θ' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (h : ∀ v, θ' (θ v) = v) (t : I) (v) :
        A θ' (t,A θ (t,v)) = v := by
      simp only [A]
      split_ifs with h0
      · rfl
      · rw [smul_inv_smul₀ h0,h,inv_smul_smul₀ h0]
    refine HomeomorphIsotopic.symm ⟨⟨A ψ,hA ψ hψ0⟩,⟨A ψ.symm,hA _ hψs0⟩,
      hinv ψ ψ.symm ψ.symm_apply_apply,hinv ψ.symm ψ ψ.apply_symm_apply,
      fun v => ite_eq_left rfl,fun v => ?_⟩
    change (if ((1:I):ℝ) = 0 then v else ((1:I):ℝ)⁻¹ • ψ (((1:I):ℝ) • v)) = ψ v
    rw [ite_eq_right (by norm_num),Set.Icc.coe_one,inv_one,one_smul,one_smul]
  exact h1.trans h2

theorem isStable_isotopic_one {φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (h : IsStableHomeomorph φ) :
    HomeomorphIsotopic φ 1 :=
  (Subgroup.closure_le (isotopicToOne n)).mpr (somewhereIdentity_subset_isotopicToOne n) h

def normalizedEmbedding (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) : Kister.Embeddings n :=
  ⟨⟨fun v => φ v - φ 0,φ.continuous.sub continuous_const⟩,
    fun _ _ h => φ.injective (sub_left_injective h),sub_self _⟩

theorem joined_of_isotopic {φ ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (h : HomeomorphIsotopic φ ψ) :
    Joined (normalizedEmbedding φ) (normalizedEmbedding ψ) := by
  obtain ⟨Φ,Ψ,h1,h2,h0,h3⟩ := h
  have hi (t : I) : Function.Injective fun v => Φ (t,v) := fun v w e => by
    have h := congrArg (fun u => Ψ (t,u)) e
    rwa [h1,h1] at h
  let G : C(I × (Fin n → ℝ),Fin n → ℝ) :=
    ⟨fun z => Φ z - Φ (z.1,0),
      Φ.continuous.sub (Φ.continuous.comp (continuous_fst.prodMk continuous_const))⟩
  let γ : I → Kister.Embeddings n := fun t =>
    ⟨G.curry t,fun _ _ e => hi t (sub_left_injective e),sub_self _⟩
  refine ⟨⟨⟨γ,G.curry.continuous.subtype_mk _⟩,?_,?_⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    change Φ (0,v) - Φ (0,0) = φ v - φ 0
    rw [h0,h0]
  · refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    change Φ (1,v) - Φ (1,0) = ψ v - ψ 0
    rw [h3,h3]

theorem joined_one_or_reflection [NeZero n] (hn : 6 ≤ n) (g : Kister.Embeddings n) :
    Joined g (normalizedEmbedding 1) ∨
      Joined g (normalizedEmbedding (coordinateReflection 0)) := by
  obtain ⟨F,hF0,hF1,-⟩ := Kister.exists_deformation n
  let h := F (g,1)
  let F₁ : Kister.Family n Unit :=
    ⟨fun _ v => h.1 v,h.1.continuous.comp continuous_snd,fun _ => h.2.1,fun _ => h.2.2⟩
  let e := Equiv.ofBijective h.1 ⟨h.2.1,hF1 g⟩
  let φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    e.toHomeomorphOfContinuousOpen h.1.continuous (F₁.isOpenMap ())
  have hφ : normalizedEmbedding φ = h := by
    refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    change h.1 v - h.1 0 = h.1 v
    rw [h.2.2,sub_zero]
  have hgh : Joined g (normalizedEmbedding φ) := by
    rw [hφ]
    refine ⟨⟨⟨fun t => F (g,t),F.continuous.comp (Continuous.prodMk_right g)⟩,hF0 g,rfl⟩⟩
  rcases isStableHomeomorph_or_reflected n hn φ with hs | hs
  · exact Or.inl (hgh.trans (joined_of_isotopic (isStable_isotopic_one hs)))
  · refine Or.inr (hgh.trans (joined_of_isotopic ?_))
    have h' := (isStable_isotopic_one hs).mul
      (HomeomorphIsotopic.refl (coordinateReflection (0 : Fin n)))
    rwa [mul_assoc,coordinateReflection_mul_self,mul_one,one_mul] at h'

theorem exists_embedding_germ (x : FiberGerm (SimplexWeight ⦋0⦌) (Fin n → ℝ)) :
    ∃ g : Kister.Embeddings n, embeddingGerm g = x := by
  induction x using Quotient.inductionOn with | _ e =>
  let p₀ : SimplexWeight ⦋0⦌ := StdSimplex.single (0 : Fin 1)
  have hp (p : SimplexWeight ⦋0⦌) : p = p₀ := by
    have h : Subsingleton (SimplexWeight ⦋0⦌) := inferInstanceAs
      (Subsingleton (StdSimplex ℝ (Fin 1)))
    exact Subsingleton.elim _ _
  have hn : (Set.ofPred fun v : Fin n → ℝ => (p₀,v) ∈ e.coordinates.source) ∈ 𝓝 0 :=
    (e.coordinates.open_source.preimage (Continuous.prodMk_right p₀)).mem_nhds (e.zero_mem p₀)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let ρ (s : ℝ) : ℝ := if s ≤ r/2 then s else r - r^2/(4 * s)
  have hρ0 : ρ 0 = 0 := ite_eq_left (by positivity)
  have hρc : Continuous ρ := by
    have h1 : ContinuousOn (fun s : ℝ => r - r^2/(4 * s)) {s | r/2 ≤ s} :=
      continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun s hs => by
          have : r/2 ≤ s := hs
          change (4:ℝ) * s ≠ 0
          linarith)
    have h2 : ContinuousOn ρ {s | r/2 ≤ s} := by
      refine h1.congr fun s hs => ?_
      have hs' : r/2 ≤ s := hs
      by_cases h : s ≤ r/2
      · have e : s = r/2 := le_antisymm h hs'
        change (if s ≤ r/2 then s else r - r^2/(4 * s)) = _
        rw [ite_eq_left h,e]
        field_simp
        ring
      · exact ite_eq_right h
    have h3 : ContinuousOn ρ {s | s ≤ r/2} :=
      continuousOn_id.congr fun s hs => ite_eq_left hs
    have h := h2.union_of_isClosed h3 (isClosed_le continuous_const continuous_id)
      (isClosed_le continuous_id continuous_const)
    have hu : (Set.ofPred fun s : ℝ => r/2 ≤ s) ∪ (Set.ofPred fun s : ℝ => s ≤ r/2) = univ :=
      eq_univ_of_forall fun s => le_total (r/2) s
    rw [hu] at h
    exact continuousOn_univ.mp h
  have hρm (s s' : ℝ) (hs : 0 ≤ s) (h : s < s') : ρ s < ρ s' := by
    have key (t : ℝ) (ht : r/2 < t) : r/2 < r - r^2/(4 * t) := by
      have : r^2/(4 * t) < r/2 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    change (if s ≤ r/2 then s else _) < if s' ≤ r/2 then s' else _
    split_ifs with h1 h2 h2
    · exact h
    · exact lt_of_le_of_lt h1 (key _ (not_le.mp h2))
    · exact absurd h2 (not_le.mpr ((not_le.mp h1).trans h))
    · have h3 : r^2/(4 * s') < r^2/(4 * s) := by
        have h4 := not_le.mp h1
        exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      linarith
  have hρr (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ρ s ∧ ρ s < r := by
    change 0 ≤ (if s ≤ r/2 then s else _) ∧ (if s ≤ r/2 then s else _) < r
    split_ifs with h
    · exact ⟨hs,by linarith⟩
    · have h1 := not_le.mp h
      have h2 : r^2/(4 * s) < r/2 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      have h3 : 0 < r^2/(4 * s) := div_pos (by positivity) (by linarith)
      exact ⟨by linarith,by linarith⟩
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) := Kister.radial ρ
  have hψc : Continuous ψ :=
    Kister.continuous_radial (ρ := fun _ : Fin n → ℝ => ρ) (x := id)
      (hρc.comp continuous_snd) (fun _ => hρ0) continuous_id
  have hψi : Function.Injective ψ := Kister.injective_radial hρ0 hρm
  have hψs (v) : (p₀,ψ v) ∈ e.coordinates.source := by
    refine hball (mem_ball_zero_iff.mpr ?_)
    rw [show ‖ψ v‖ = ρ ‖v‖ from Kister.norm_radial hρ0 (fun s hs => (hρr s hs).1) v]
    exact (hρr _ (norm_nonneg v)).2
  have hψ0 : ψ 0 = 0 := by
    change Kister.radial ρ 0 = 0
    exact Kister.radial_of_eq (by rw [norm_zero,hρ0])
  let f (v : Fin n → ℝ) : Fin n → ℝ := (e.coordinates (p₀,ψ v)).2
  have hfc : Continuous f := continuous_snd.comp
    (e.coordinates.continuousOn.comp_continuous (continuous_const.prodMk hψc) hψs)
  have hfi : Function.Injective f := fun v w h => by
    have h1 : e.coordinates (p₀,ψ v) = e.coordinates (p₀,ψ w) :=
      Prod.ext ((e.projection_eq _ (hψs v)).trans (e.projection_eq _ (hψs w)).symm) h
    exact hψi (congrArg Prod.snd (e.coordinates.injOn (hψs v) (hψs w) h1))
  have hf0 : f 0 = 0 := by
    change (e.coordinates (p₀,ψ 0)).2 = 0
    rw [hψ0,e.zero_apply]
  refine ⟨⟨⟨f,hfc⟩,hfi,hf0⟩,(FiberGerm.mk_eq_iff _ _).mpr ?_⟩
  refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
  have h0 : z.2 = 0 := hz.2
  have hc : ContinuousAt (fun w : SimplexWeight ⦋0⦌ × (Fin n → ℝ) => w.2) z :=
    continuous_snd.continuousAt
  have hsmall : ∀ᶠ w in 𝓝 z, ‖w.2‖ < r/2 := by
    have h2 : ‖z.2‖ < r/2 := by
      rw [h0,norm_zero]
      positivity
    exact hc.norm.eventually_lt_const h2
  filter_upwards [hsmall] with w hw
  refine Prod.ext ?_ ?_
  · have hws : w ∈ e.coordinates.source := by
      have h1 : (p₀,w.2) ∈ e.coordinates.source := hball (mem_ball_zero_iff.mpr (by linarith))
      rwa [←hp w.1] at h1
    exact (e.projection_eq w hws).symm
  · have hψw : ψ w.2 = w.2 := Kister.radial_of_eq (ite_eq_left hw.le)
    change (e.coordinates (p₀,ψ w.2)).2 = (e.coordinates w).2
    rw [hψw,←hp w.1]

theorem embeddingGerm_reflection_mem [NeZero n] (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hφ : φ = 1 ∨ φ = coordinateReflection 0) :
    embeddingGerm (normalizedEmbedding φ) ∈ orthGerms (SimplexWeight ⦋0⦌) n := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i => if φ = 1 then 1 else if i = 0 then -1 else 1
  have hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    split_ifs <;> norm_num
  have hv (v : Fin n → ℝ) : φ v - φ 0 = M.mulVec v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    rcases hφ with h | h
    · rw [ite_eq_left h,h]
      change v i - 0 = 1 * v i
      rw [sub_zero,one_mul]
    · by_cases h1 : φ = 1
      · rw [ite_eq_left h1,h1]
        change v i - 0 = 1 * v i
        rw [sub_zero,one_mul]
      · rw [ite_eq_right h1,h,Pi.sub_apply,coordinateReflection_apply,coordinateReflection_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Function.update_self,Function.update_self,ite_eq_left rfl,Pi.zero_apply,neg_zero,
            sub_zero,neg_one_mul]
        · rw [Function.update_of_ne hi,Function.update_of_ne hi,ite_eq_right hi,Pi.zero_apply,
            sub_zero,one_mul]
  refine (mem_orthGerms_iff _).mpr ⟨ContinuousMap.const _ M,fun _ => hM,
    Eventually.of_forall fun z => Prod.ext rfl ?_⟩
  exact hv z.2

theorem exists_family_homotopy [NeZero n] (hn : 6 ≤ n) (x : TopModOSphere n 0) :
    TopModOHomotopic x ⟨1,fun m _ hm => absurd hm (Nat.not_lt_zero m)⟩ := by
  obtain ⟨g,hg⟩ := exists_embedding_germ x.val
  obtain ⟨φ,hφ,γ⟩ : ∃ φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (φ = 1 ∨ φ = coordinateReflection 0) ∧
      Joined g (normalizedEmbedding φ) := by
    rcases joined_one_or_reflection hn g with h | h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨γ⟩ := γ
  let H := FiberGerm.mk (familyGerm (pathFamily γ.toContinuousMap))
  have h0 : FiberGerm.changeBase (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋0⦌,I × SimplexWeight ⦋0⦌)) H = x.val * 1 := by
    rw [mul_one,←hg]
    refine (FiberGerm.mk_eq_iff _ _).mpr (Eventually.of_forall fun z => ?_)
    change (z.1,(γ 0).1 z.2) = (z.1,g.1 z.2)
    rw [γ.source]
  have h1 : FiberGerm.changeBase (⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋0⦌,I × SimplexWeight ⦋0⦌)) H =
      1 * embeddingGerm (normalizedEmbedding φ) := by
    rw [one_mul]
    refine (FiberGerm.mk_eq_iff _ _).mpr (Eventually.of_forall fun z => ?_)
    change (z.1,(γ 1).1 z.2) = (z.1,(normalizedEmbedding φ).1 z.2)
    rw [γ.target]
  refine topModOHomotopic_of_family x _ H 1 _ (one_mem _)
    (embeddingGerm_reflection_mem φ hφ) h0 h1 fun i => ?_
  have : IsEmpty (faceSet 0 i) := by
    refine ⟨fun p => ?_⟩
    have h := p.1.total
    rw [Finsupp.sum_fintype _ _ fun _ => rfl,Fin.sum_univ_one,
      show (0 : Fin 1) = i from Subsingleton.elim _ _,show p.1.weights i = 0 from p.2] at h
    exact zero_ne_one h
  exact mem_orthGerms_of_isEmpty _

theorem subsingleton_topModOHomotopyGroup_zero : Subsingleton (TopModOHomotopyGroup 0) := by
  let u (d : ℕ) : TopModOSphere d 0 := ⟨1,fun m _ hm => absurd hm (Nat.not_lt_zero m)⟩
  let st (d : ℕ) (x : TopModOSphere d 0) : TopModOSphere (d+1) 0 :=
    ⟨FiberGerm.realStabilize d x.val,fun m _ hm => absurd hm (Nat.not_lt_zero m)⟩
  have hst (d : ℕ) (x : TopModOSphere d 0) :
      (Quot.mk (TopModORel 0) ⟨d,x⟩ : TopModOHomotopyGroup 0) =
        Quot.mk (TopModORel 0) ⟨d+1,st d x⟩ :=
    Quot.sound (Or.inr ⟨rfl,rfl⟩)
  have hu (d : ℕ) : st d (u d) = u (d+1) := Subtype.ext (map_one (FiberGerm.realStabilize d))
  have hu0 (d : ℕ) : (Quot.mk (TopModORel 0) ⟨d,u d⟩ : TopModOHomotopyGroup 0) =
      Quot.mk (TopModORel 0) ⟨0,u 0⟩ := by
    induction d with
    | zero => rfl
    | succ d ih => rw [←ih,hst d (u d),hu]
  have key (k d : ℕ) (hk : 6 ≤ d + k) (x : TopModOSphere d 0) :
      (Quot.mk (TopModORel 0) ⟨d,x⟩ : TopModOHomotopyGroup 0) = Quot.mk (TopModORel 0) ⟨0,u 0⟩ := by
    induction k generalizing d with
    | zero =>
      have : NeZero d := ⟨by omega⟩
      have h := exists_family_homotopy (by omega : 6 ≤ d) x
      exact (Quot.sound (show TopModORel 0 ⟨d,x⟩ ⟨d,u d⟩ from Or.inl ⟨rfl,h⟩)).trans (hu0 d)
    | succ k ih => exact (hst d x).trans (ih (d+1) (by omega) (st d x))
  refine ⟨fun a b => ?_⟩
  have h (a : TopModOHomotopyGroup 0) : a = Quot.mk (TopModORel 0) ⟨0,u 0⟩ := by
    induction a using Quot.ind with | _ z =>
    exact key 6 z.1 (by omega) z.2
  rw [h a,h b]

end Novikov.StableSmoothing
