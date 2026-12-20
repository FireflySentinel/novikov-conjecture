module

public import Novikov.FormTensorStructure

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C)
variable {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X T ι)

theorem chain_sum_f {V : Type*} [Category V] [Preadditive V] {τ : Type*} {c : ComplexShape τ}
    {A B : HomologicalComplex V c} {κ : Type*} (s : Finset κ) (g : κ → (A ⟶ B)) (m : τ) :
    (∑ i ∈ s, g i).f m = ∑ i ∈ s, (g i).f m :=
  map_sum (AddMonoidHom.mk' (fun h : A ⟶ B => h.f m) (fun _ _ => rfl)) g s

theorem chain_homotopy_sum {V : Type*} [Category V] [Preadditive V] {τ : Type*} {c : ComplexShape τ}
    {A B : HomologicalComplex V c} {κ : Type*} (s : Finset κ) (f g : κ → (A ⟶ B))
    (h : ∀ i, Nonempty (Homotopy (f i) (g i))) : Nonempty (Homotopy (∑ i ∈ s, f i) (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Homotopy.ofEq (by rw [Finset.sum_empty,Finset.sum_empty])⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    obtain ⟨H⟩ := ih
    obtain ⟨K⟩ := h a
    exact ⟨K.add H⟩

theorem orientationSign_mul_self (x : ℤ) : orientationSign x*orientationSign x = 1 := by
  unfold orientationSign
  split <;> norm_num

namespace FormFrame

def inclAt (i : ι) (a m : ℤ) (h : a=m-F.degree i) : X.X a ⟶ T.X m :=
  eqToHom (congrArg X.X h) ≫ F.incl i m

def projAt (i : ι) (a m : ℤ) (h : a=m-F.degree i) : T.X m ⟶ X.X a :=
  (F.projection i).f m ≫ eqToHom (congrArg X.X h.symm)

theorem inclAt_d (i : ι) (a a' m m' : ℤ) (h : a=m-F.degree i) (h' : a'=m'-F.degree i) :
    F.inclAt i a m h ≫ T.d m m' = X.d a a' ≫ F.inclAt i a' m' h' := by
  subst h h'
  simp only [inclAt,eqToHom_refl,Category.id_comp]
  exact F.incl_d i m m'

theorem d_projAt (i : ι) (a a' m m' : ℤ) (h : a=m-F.degree i) (h' : a'=m'-F.degree i) :
    T.d m m' ≫ F.projAt i a' m' h' = F.projAt i a m h ≫ X.d a a' := by
  subst h h'
  exact (congrArg (T.d m m' ≫ ·) (Category.comp_id _)).trans (((F.projection i).comm m m').symm.trans
    (congrArg (· ≫ X.d (m-F.degree i) (m'-F.degree i)) (Category.comp_id ((F.projection i).f m))).symm)

theorem inclAt_projAt (i : ι) (a m : ℤ) (h : a=m-F.degree i) : F.inclAt i a m h ≫ F.projAt i a m h = 𝟙 _ := by
  subst h
  exact (congrArg₂ (fun u v => u ≫ v) (Category.id_comp (F.incl i m)) (Category.comp_id ((F.projection i).f m))).trans
    (congrArg (fun g => g.f m) (F.inclusion_projection i))

theorem inclAt_projAt_ne {i j : ι} (hij : i≠j) (a b m : ℤ) (h : a=m-F.degree i) (h' : b=m-F.degree j) :
    F.inclAt i a m h ≫ F.projAt j b m h' = 0 := by
  subst h h'
  exact (congrArg₂ (fun u v => u ≫ v) (Category.id_comp (F.incl i m)) (Category.comp_id ((F.projection j).f m))).trans
    (congrArg (fun g => g.f m) (F.orthogonal i j hij))

theorem sum_projAt_inclAt (m : ℤ) (a : ι → ℤ) (h : ∀ i, a i=m-F.degree i) :
    ∑ i, F.projAt i (a i) m (h i) ≫ F.inclAt i (a i) m (h i) = 𝟙 (T.X m) := by
  have ha : a=fun i => m-F.degree i := funext h
  subst ha
  have ht := congrArg (fun g : T ⟶ T => g.f m) F.total
  rw [chain_sum_f] at ht
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) ht
  exact congrArg₂ (fun u v => u ≫ v) (Category.comp_id ((F.projection i).f m)) (Category.id_comp (F.incl i m))

theorem bounded (F : FormFrame X T ι) (hx : boundedProjectiveChain X) : boundedProjectiveChain T := by
  obtain ⟨a,b,hab⟩ := hx
  refine ⟨a-∑ i, |F.degree i|,b+∑ i, |F.degree i|,fun m hm => ?_⟩
  rw [IsZero.iff_id_eq_zero,←F.sum_projAt_inclAt m (fun i => m-F.degree i) (fun _ => rfl)]
  apply Finset.sum_eq_zero
  intro i _
  have hi : |F.degree i| ≤ ∑ j, |F.degree j| :=
    Finset.single_le_sum (f:=fun j => |F.degree j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hz : IsZero (X.X (m-F.degree i)) := by
    apply hab
    have h₁ := le_abs_self (F.degree i)
    have h₂ := neg_abs_le (F.degree i)
    omega
  rw [hz.eq_of_src (F.inclAt i _ m rfl) 0,comp_zero]

variable {N n n' : ℤ}

def dualInclusion (i : ι) (k : ℤ) (hk : k+F.degree i=N) (hn : n'=n+N) :
    projectiveDualChain d n' T ⟶ evenShiftChain (projectiveDualChain d n X) k where
  f m := orientationSign (F.degree i*(m-k)) • projectiveAdjoint d (F.inclAt i (n-(m-k)) (n'-m) (by omega))
  comm' m m' hmm := by
    change m'+1=m at hmm
    subst hmm
    change (orientationSign (F.degree i*(m'+1-k)) •
          projectiveAdjoint d (F.inclAt i (n-(m'+1-k)) (n'-(m'+1)) (by omega))) ≫
        (orientationSign (n-(m'+1-k)+1) • projectiveAdjoint d (X.d (n-(m'-k)) (n-(m'+1-k)))) =
      (orientationSign (n'-(m'+1)+1) • projectiveAdjoint d (T.d (n'-m') (n'-(m'+1)))) ≫
        (orientationSign (F.degree i*(m'-k)) • projectiveAdjoint d (F.inclAt i (n-(m'-k)) (n'-m') (by omega)))
    rw [zsmul_comp,comp_zsmul,zsmul_comp,comp_zsmul,smul_smul,smul_smul,←projectiveAdjoint_comp,
      ←projectiveAdjoint_comp,F.inclAt_d i (n-(m'-k)) (n-(m'+1-k)) (n'-m') (n'-(m'+1)) (by omega) (by omega)]
    congr 1
    rw [←orientationSign_add,←orientationSign_add]
    congr 1
    subst hk hn
    ring

def dualProjection (i : ι) (k : ℤ) (hk : k+F.degree i=N) (hn : n'=n+N) :
    evenShiftChain (projectiveDualChain d n X) k ⟶ projectiveDualChain d n' T where
  f m := orientationSign (F.degree i*(m-k)) • projectiveAdjoint d (F.projAt i (n-(m-k)) (n'-m) (by omega))
  comm' m m' hmm := by
    change m'+1=m at hmm
    subst hmm
    change (orientationSign (F.degree i*(m'+1-k)) •
          projectiveAdjoint d (F.projAt i (n-(m'+1-k)) (n'-(m'+1)) (by omega))) ≫
        (orientationSign (n'-(m'+1)+1) • projectiveAdjoint d (T.d (n'-m') (n'-(m'+1)))) =
      (orientationSign (n-(m'+1-k)+1) • projectiveAdjoint d (X.d (n-(m'-k)) (n-(m'+1-k)))) ≫
        (orientationSign (F.degree i*(m'-k)) • projectiveAdjoint d (F.projAt i (n-(m'-k)) (n'-m') (by omega)))
    rw [zsmul_comp,comp_zsmul,zsmul_comp,comp_zsmul,smul_smul,smul_smul,←projectiveAdjoint_comp,
      ←projectiveAdjoint_comp,F.d_projAt i (n-(m'-k)) (n-(m'+1-k)) (n'-m') (n'-(m'+1)) (by omega) (by omega)]
    congr 1
    rw [←orientationSign_add,←orientationSign_add,
      show F.degree i*(m'+1-k)+(n'-(m'+1)+1) = n-(m'+1-k)+1+F.degree i*(m'-k)+2*F.degree i by
        subst hk hn; ring,
      orientationSign_add_two_mul]

theorem dualProjection_dualInclusion (i : ι) (k : ℤ) (hk : k+F.degree i=N) (hn : n'=n+N) :
    F.dualProjection d i k hk hn ≫ F.dualInclusion d i k hk hn = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext m
  change (orientationSign (F.degree i*(m-k)) • projectiveAdjoint d (F.projAt i (n-(m-k)) (n'-m) (by omega))) ≫
    (orientationSign (F.degree i*(m-k)) • projectiveAdjoint d (F.inclAt i (n-(m-k)) (n'-m) (by omega))) = 𝟙 _
  rw [zsmul_comp,comp_zsmul,smul_smul,orientationSign_mul_self,one_smul,←projectiveAdjoint_comp,
    F.inclAt_projAt,projectiveAdjoint_id]

theorem dualProjection_dualInclusion_ne {i j : ι} (hij : i≠j) (k k' : ℤ) (hk : k+F.degree i=N)
    (hk' : k'+F.degree j=N) (hn : n'=n+N) :
    F.dualProjection d i k hk hn ≫ F.dualInclusion d j k' hk' hn = 0 := by
  apply HomologicalComplex.Hom.ext
  funext m
  change (orientationSign (F.degree i*(m-k)) • projectiveAdjoint d (F.projAt i (n-(m-k)) (n'-m) (by omega))) ≫
    (orientationSign (F.degree j*(m-k')) • projectiveAdjoint d (F.inclAt j (n-(m-k')) (n'-m) (by omega))) = 0
  rw [zsmul_comp,comp_zsmul,←projectiveAdjoint_comp,F.inclAt_projAt_ne hij.symm,
    show projectiveAdjoint d (0 : X.X (n-(m-k')) ⟶ X.X (n-(m-k))) = 0 from map_zero (projectiveAdjointHom d _ _),
    smul_zero,smul_zero]

theorem sum_dualInclusion_dualProjection (k : ι → ℤ) (hk : ∀ i, k i+F.degree i=N) (hn : n'=n+N) :
    ∑ i, F.dualInclusion d i (k i) (hk i) hn ≫ F.dualProjection d i (k i) (hk i) hn = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext m
  rw [chain_sum_f]
  have hi (i : ι) : (F.dualInclusion d i (k i) (hk i) hn ≫ F.dualProjection d i (k i) (hk i) hn).f m =
      projectiveAdjointHom d (T.X (n'-m)) (T.X (n'-m))
        (F.projAt i (n-(m-k i)) (n'-m) (by have := hk i; omega) ≫
          F.inclAt i (n-(m-k i)) (n'-m) (by have := hk i; omega)) := by
    change (orientationSign (F.degree i*(m-k i)) •
        projectiveAdjoint d (F.inclAt i (n-(m-k i)) (n'-m) (by have := hk i; omega))) ≫
      (orientationSign (F.degree i*(m-k i)) •
        projectiveAdjoint d (F.projAt i (n-(m-k i)) (n'-m) (by have := hk i; omega))) =
      projectiveAdjoint d (_ ≫ _)
    rw [zsmul_comp,comp_zsmul,smul_smul,orientationSign_mul_self,one_smul,projectiveAdjoint_comp]
  exact (Finset.sum_congr rfl (fun i _ => hi i)).trans ((map_sum (projectiveAdjointHom d _ _) _ _).symm.trans
    ((congrArg (projectiveAdjoint d)
      (F.sum_projAt_inclAt (n'-m) (fun i => n-(m-k i)) (fun i => by have := hk i; omega))).trans
        (projectiveAdjoint_id d _)))

end FormFrame

def pairedForm {𝕜 : Type*} [Field 𝕜] (σ : ι → ι) (w : ι → 𝕜) (i j : ι) : 𝕜 := if j=σ i then w i else 0

omit [Fintype ι] in
theorem pairedForm_symmetric {𝕜 : Type*} [Field 𝕜] (σ : ι → ι) (w : ι → 𝕜) (hσ : Function.Involutive σ) (deg : ι → ℤ)
    (hw : ∀ i, w i = (orientationSign (deg i*deg (σ i)) : 𝕜)*w (σ i)) (i j : ι) :
    pairedForm σ w i j = (orientationSign (deg i*deg j) : 𝕜)*pairedForm σ w j i := by
  unfold pairedForm
  by_cases h : j=σ i
  · have h' : i=σ j := by rw [h,hσ]
    rw [ite_eq_left h,ite_eq_left h',h]
    exact hw i
  · have h' : ¬i=σ j := fun e => h (by rw [e,hσ])
    rw [ite_eq_right h,ite_eq_right h',mul_zero]

structure MonomialForm (𝕜 : Type*) [Field 𝕜] (F : FormFrame X T ι) (N : ℤ) where
  partner : ι → ι
  involutive : Function.Involutive partner
  degree_add : ∀ i, F.degree i+F.degree (partner i) = N
  weight : ι → 𝕜
  weight_ne : ∀ i, weight i≠0
  weight_symm : ∀ i, weight i = (orientationSign (F.degree i*F.degree (partner i)) : 𝕜)*weight (partner i)

variable {𝕜 : Type*} [Field 𝕜] [CategoryTheory.Linear 𝕜 (Karoubi C)]
  (htr : ∀ (P Q : Karoubi C) (c : 𝕜) (f : projectiveDualObj d P ⟶ Q),
    pairingTranspose d (c • f) = c • pairingTranspose d f)
  {N n n' : ℤ} (B : MonomialForm 𝕜 F N)

def monomialStructure (h : n'=n+N) (p : SymmetricStructure d X n) : SymmetricStructure d T n' :=
  formStructure d F N (pairedForm B.partner B.weight) htr
    (pairedForm_symmetric B.partner B.weight B.involutive F.degree B.weight_symm) h p

theorem monomialStructure_chainMap (h : n'=n+N) (p : SymmetricStructure d X n) :
    (monomialStructure d F htr B h p).chainMap d =
      ∑ i, B.weight i • (F.dualInclusion d i (F.degree (B.partner i))
          (by have := B.degree_add i; omega) h ≫
        evenShiftMap (p.chainMap d) (F.degree (B.partner i)) ≫ F.inclusion (B.partner i)) := by
  apply HomologicalComplex.Hom.ext
  funext m
  rw [chain_sum_f]
  change formPairing d F N (pairedForm B.partner B.weight) n n' h p.leading ⟨(n'-m,m),by dsimp; omega⟩ = _
  rw [formPairing_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hz (j : ι) (hj : j≠B.partner i) :
      formTerm d F N (pairedForm B.partner B.weight) n n' h p.leading ⟨(n'-m,m),by dsimp; omega⟩ i j = 0 := by
    unfold formTerm
    split
    · have hc : formCoefficient F (pairedForm B.partner B.weight) i j m = 0 := by
        unfold formCoefficient pairedForm
        rw [ite_eq_right hj,zero_mul]
      rw [hc,zero_smul]
    · rfl
  rw [Finset.sum_eq_single (B.partner i) (fun j _ hj => hz j hj) (fun hn => absurd (Finset.mem_univ _) hn)]
  unfold formTerm
  rw [dite_eq_left (B.degree_add i)]
  have hi := B.degree_add i
  have hp (a : ℤ) (ha : a=n'-m-F.degree i) (hb : a+(m-F.degree (B.partner i))=n) :
      projectiveAdjoint d (F.inclAt i a (n'-m) ha) ≫ p.leading ⟨(a,m-F.degree (B.partner i)),hb⟩ =
        projectiveAdjoint d (F.incl i (n'-m)) ≫
          p.leading ⟨(n'-m-F.degree i,m-F.degree (B.partner i)),by dsimp; omega⟩ := by
    subst ha
    simp only [FormFrame.inclAt,eqToHom_refl,Category.id_comp]
  have hc : formCoefficient F (pairedForm B.partner B.weight) i (B.partner i) m =
      B.weight i*(orientationSign (F.degree i*(m-F.degree (B.partner i))) : 𝕜) := by
    unfold formCoefficient pairedForm
    rw [ite_eq_left rfl]
  change formCoefficient F (pairedForm B.partner B.weight) i (B.partner i) m •
      (projectiveAdjoint d (F.incl i (n'-m)) ≫
        p.leading ⟨(n'-m-F.degree i,m-F.degree (B.partner i)),by dsimp; omega⟩ ≫ F.incl (B.partner i) m) =
    B.weight i • ((orientationSign (F.degree i*(m-F.degree (B.partner i))) •
        projectiveAdjoint d (F.inclAt i (n-(m-F.degree (B.partner i))) (n'-m) (by omega))) ≫
      p.leading ⟨(n-(m-F.degree (B.partner i)),m-F.degree (B.partner i)),by dsimp; omega⟩ ≫
        F.incl (B.partner i) m)
  rw [hc,zsmul_comp,←Category.assoc (projectiveAdjoint d (F.inclAt i _ (n'-m) _)),
    hp (n-(m-F.degree (B.partner i))) (by omega) (by omega),Category.assoc,
    ←Int.cast_smul_eq_zsmul 𝕜 (orientationSign (F.degree i*(m-F.degree (B.partner i)))),smul_smul]

def monomialInverse (h : n'=n+N) (g : X ⟶ projectiveDualChain d n X) : T ⟶ projectiveDualChain d n' T :=
  ∑ i, (B.weight i)⁻¹ • (F.projection (B.partner i) ≫ evenShiftMap g (F.degree (B.partner i)) ≫
    F.dualProjection d i (F.degree (B.partner i)) (by have := B.degree_add i; omega) h)

theorem monomial_formInv (h : n'=n+N) (p : SymmetricStructure d X n) (g : X ⟶ projectiveDualChain d n X)
    (H : Homotopy (p.chainMap d ≫ g) (𝟙 _)) :
    Nonempty (Homotopy ((monomialStructure d F htr B h p).chainMap d ≫ monomialInverse d F B h g) (𝟙 _)) := by
  have hk (i : ι) : F.degree (B.partner i)+F.degree i=N := by have := B.degree_add i; omega
  have he : (monomialStructure d F htr B h p).chainMap d ≫ monomialInverse d F B h g =
      ∑ i, F.dualInclusion d i (F.degree (B.partner i)) (hk i) h ≫
        evenShiftMap (p.chainMap d ≫ g) (F.degree (B.partner i)) ≫
          F.dualProjection d i (F.degree (B.partner i)) (hk i) h := by
    rw [monomialStructure_chainMap,monomialInverse,sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [comp_sum,Finset.sum_eq_single i]
    · rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,
        mul_inv_cancel₀ (B.weight_ne i),one_smul,evenShiftMap_comp]
      simp only [Category.assoc]
      rw [←Category.assoc (F.inclusion (B.partner i)),F.inclusion_projection,Category.id_comp]
    · intro j _ hj
      have hne : B.partner i≠B.partner j := fun e => hj (B.involutive.injective e).symm
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
      simp only [Category.assoc]
      rw [←Category.assoc (F.inclusion (B.partner i)),F.orthogonal _ _ hne,zero_comp,comp_zero,comp_zero,
        smul_zero,smul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  have hs := chain_homotopy_sum Finset.univ
    (fun i => F.dualInclusion d i (F.degree (B.partner i)) (hk i) h ≫
      evenShiftMap (p.chainMap d ≫ g) (F.degree (B.partner i)) ≫
        F.dualProjection d i (F.degree (B.partner i)) (hk i) h)
    (fun i => F.dualInclusion d i (F.degree (B.partner i)) (hk i) h ≫
      F.dualProjection d i (F.degree (B.partner i)) (hk i) h)
    (fun i => ⟨((evenShiftHomotopy H (F.degree (B.partner i))).compRight _).compLeft _ |>.trans
      (Homotopy.ofEq (by rw [evenShiftMap_id,Category.id_comp]))⟩)
  obtain ⟨K⟩ := hs
  exact ⟨(Homotopy.ofEq he).trans (K.trans (Homotopy.ofEq
    (F.sum_dualInclusion_dualProjection d (fun i => F.degree (B.partner i)) hk h)))⟩

theorem monomial_invForm (h : n'=n+N) (p : SymmetricStructure d X n) (g : X ⟶ projectiveDualChain d n X)
    (H : Homotopy (g ≫ p.chainMap d) (𝟙 _)) :
    Nonempty (Homotopy (monomialInverse d F B h g ≫ (monomialStructure d F htr B h p).chainMap d) (𝟙 _)) := by
  have hk (i : ι) : F.degree (B.partner i)+F.degree i=N := by have := B.degree_add i; omega
  have he : monomialInverse d F B h g ≫ (monomialStructure d F htr B h p).chainMap d =
      ∑ i, F.projection (B.partner i) ≫ evenShiftMap (g ≫ p.chainMap d) (F.degree (B.partner i)) ≫
        F.inclusion (B.partner i) := by
    rw [monomialStructure_chainMap,monomialInverse,sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [comp_sum,Finset.sum_eq_single i]
    · rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,
        inv_mul_cancel₀ (B.weight_ne i),one_smul,evenShiftMap_comp]
      simp only [Category.assoc]
      rw [←Category.assoc (F.dualProjection d i _ (hk i) h),F.dualProjection_dualInclusion,Category.id_comp]
    · intro j _ hj
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
      simp only [Category.assoc]
      rw [←Category.assoc (F.dualProjection d i _ (hk i) h),
        F.dualProjection_dualInclusion_ne d hj.symm,zero_comp,comp_zero,comp_zero,smul_zero,smul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  have hs := chain_homotopy_sum Finset.univ
    (fun i => F.projection (B.partner i) ≫ evenShiftMap (g ≫ p.chainMap d) (F.degree (B.partner i)) ≫
      F.inclusion (B.partner i))
    (fun i => F.projection (B.partner i) ≫ F.inclusion (B.partner i))
    (fun i => ⟨((evenShiftHomotopy H (F.degree (B.partner i))).compRight _).compLeft _ |>.trans
      (Homotopy.ofEq (by rw [evenShiftMap_id,Category.id_comp]))⟩)
  obtain ⟨K⟩ := hs
  have ht : ∑ i, F.projection (B.partner i) ≫ F.inclusion (B.partner i) = 𝟙 T :=
    (Equiv.sum_comp (B.involutive.toPerm B.partner) (fun i => F.projection i ≫ F.inclusion i)).trans F.total
  exact ⟨(Homotopy.ofEq he).trans (K.trans (Homotopy.ofEq ht))⟩

def monomialPoincare (h : n'=n+N) (p : SymmetricPoincareComplex d n) (F : FormFrame p.chain T ι)
    (B : MonomialForm 𝕜 F N) : SymmetricPoincareComplex d n' where
  chain := T
  bounded := F.bounded p.bounded
  structureData := monomialStructure d F htr B h p.structureData
  homotopyInverse := monomialInverse d F B h p.homotopyInverse
  formInv := (monomial_formInv d F htr B h p.structureData p.homotopyInverse p.formInv).some
  invForm := (monomial_invForm d F htr B h p.structureData p.homotopyInverse p.invForm).some

end Novikov.AdditiveAdjoint
