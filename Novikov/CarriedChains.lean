module

public import Novikov.OrthogonalUnitaryHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov.PontryaginDef

section Carried

variable (S : SSet.{0}) (A : S.Elementsᵒᵖ ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)

abbrev carriedElement {p : ℕ} (σ : S _⦋p⦌) : S.Elements :=
  S.elementsMk (op ⦋p⦌) σ

def carriedFace {p k : ℕ} (σ : S _⦋p⦌) (α : ⦋k⦌ ⟶ ⦋p⦌) :
    carriedElement S σ ⟶ carriedElement S (S.map α.op σ) :=
  { hom := α.op, map_val := rfl }

abbrev carriedChains {p : ℕ} (σ : S _⦋p⦌) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  A.obj (op (carriedElement S σ))

def carriedPush {p k : ℕ} (σ : S _⦋p⦌) (α : ⦋k⦌ ⟶ ⦋p⦌) (q : ℕ) :
    (carriedChains S A (S.map α.op σ)).X q →ₗ[ℚ] (carriedChains S A σ).X q :=
  ((A.map (carriedFace S σ α).op).f q).hom

def carriedBoundary (p q : ℕ) (X : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q) (σ : S _⦋p+1⦌) :
    (carriedChains S A σ).X q :=
  ∑ i : Fin (p+2), (-1 : ℚ)^i.val • carriedPush S A σ (SimplexCategory.δ i) q (X (S.δ i σ))

theorem carriedMap_independent {p k : ℕ} {σ : S _⦋p⦌} {τ τ' : S _⦋k⦌}
    (u : carriedElement S σ ⟶ carriedElement S τ) (v : carriedElement S σ ⟶ carriedElement S τ')
    (h : u.hom=v.hom) (q : ℕ) (X : ∀ τ : S _⦋k⦌, (carriedChains S A τ).X q) :
    ((A.map u.op).f q).hom (X τ)=((A.map v.op).f q).hom (X τ') := by
  have hτ : τ=τ' := by
    have hu : S.map u.hom σ=τ := u.map_val
    have hv : S.map v.hom σ=τ' := v.map_val
    rw [←hu,←hv,h]
  subst hτ
  have he : u=v := Functor.Elements.Hom.ext h
  rw [he]

theorem carriedPush_d {p k : ℕ} (σ : S _⦋p⦌) (α : ⦋k⦌ ⟶ ⦋p⦌) (q r : ℕ)
    (x : (carriedChains S A (S.map α.op σ)).X q) :
    (carriedChains S A σ).d q r (carriedPush S A σ α q x)=
      carriedPush S A σ α r ((carriedChains S A (S.map α.op σ)).d q r x) :=
  ConcreteCategory.congr_hom ((A.map (carriedFace S σ α).op).comm q r) x

theorem carriedBoundary_d (p q r : ℕ) (X : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q) (σ : S _⦋p+1⦌) :
    (carriedChains S A σ).d q r (carriedBoundary S A p q X σ)=
      carriedBoundary S A p r (fun τ => (carriedChains S A τ).d q r (X τ)) σ := by
  unfold carriedBoundary
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (map_smul ((carriedChains S A σ).d q r).hom _ _).trans
    (congrArg _ (carriedPush_d S A σ _ q r _))

theorem carriedBoundary_add (p q : ℕ) (X Y : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q) (σ : S _⦋p+1⦌) :
    carriedBoundary S A p q (fun τ => X τ+Y τ) σ=
      carriedBoundary S A p q X σ+carriedBoundary S A p q Y σ := by
  unfold carriedBoundary
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (congrArg _ (map_add (carriedPush S A σ (SimplexCategory.δ i) q) _ _)).trans (smul_add _ _ _)

theorem carriedBoundary_smul (p q : ℕ) (c : ℚ) (X : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q)
    (σ : S _⦋p+1⦌) :
    carriedBoundary S A p q (fun τ => c • X τ) σ=c • carriedBoundary S A p q X σ := by
  unfold carriedBoundary
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (congrArg _ (map_smul (carriedPush S A σ (SimplexCategory.δ i) q) _ _)).trans (smul_comm _ _ _)

theorem carriedBoundary_boundary (p q : ℕ) (X : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q)
    (σ : S _⦋p+2⦌) :
    carriedBoundary S A (p+1) q (fun τ => carriedBoundary S A p q X τ) σ=0 := by
  let F : (⦋p⦌ ⟶ ⦋p+2⦌) → (carriedChains S A σ).X q :=
    fun α => carriedPush S A σ α q (X (S.map α.op σ))
  have hF (i : Fin (p+3)) (j : Fin (p+2)) :
      carriedPush S A σ (SimplexCategory.δ i) q
        (carriedPush S A (S.δ i σ) (SimplexCategory.δ j) q (X (S.δ j (S.δ i σ))))=
        F (SimplexCategory.δ j ≫ SimplexCategory.δ i) := by
    let u : carriedElement S σ ⟶ carriedElement S (S.δ j (S.δ i σ)) :=
      carriedFace S σ (SimplexCategory.δ i) ≫ carriedFace S (S.δ i σ) (SimplexCategory.δ j)
    have h := carriedMap_independent S A u
      (carriedFace S σ (SimplexCategory.δ j ≫ SimplexCategory.δ i)) rfl q X
    have hm : A.map u.op=A.map (carriedFace S (S.δ i σ) (SimplexCategory.δ j)).op ≫
        A.map (carriedFace S σ (SimplexCategory.δ i)).op :=
      A.map_comp _ _
    change ((A.map u.op).f q).hom _=F _ at h
    rw [hm] at h
    exact h
  let T : SSet.{0} := SSet.stdSimplex.obj ⦋p+2⦌
  let L : freeSimplicialChain T p →ₗ[ℚ] (carriedChains S A σ).X q :=
    Finsupp.linearCombination ℚ (fun θ : T _⦋p⦌ => F (SSet.stdSimplex.objEquiv θ))
  have hL (θ : T _⦋p⦌) : L (Finsupp.single θ 1)=F (SSet.stdSimplex.objEquiv θ) :=
    (Finsupp.linearCombination_single ℚ 1 θ).trans (one_smul ℚ _)
  let e : T _⦋p+2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p+2⦌)
  have h0 : ∑ i : Fin (p+3),
      L (freeSimplicialBoundary T p ((-1 : ℚ)^i.val • Finsupp.single (T.δ i e) 1))=0 := by
    rw [←map_sum,←map_sum,←freeSimplicialBoundary_single T (p+1) e 1,freeSimplicialBoundary_sq_zero,
      map_zero]
  unfold carriedBoundary
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h0
  have h₁ : carriedPush S A σ (SimplexCategory.δ i) q (∑ j : Fin (p+2), (-1 : ℚ)^j.val •
      carriedPush S A (S.δ i σ) (SimplexCategory.δ j) q (X (S.δ j (S.δ i σ))))=
      ∑ j : Fin (p+2), (-1 : ℚ)^j.val • F (SimplexCategory.δ j ≫ SimplexCategory.δ i) := by
    refine (map_sum (carriedPush S A σ (SimplexCategory.δ i) q) _ _).trans
      (Finset.sum_congr rfl (fun j _ => ?_))
    exact (map_smul (carriedPush S A σ (SimplexCategory.δ i) q) _ _).trans (congrArg _ (hF i j))
  have h₂ : L (freeSimplicialBoundary T p ((-1 : ℚ)^i.val • Finsupp.single (T.δ i e) 1))=
      (-1 : ℚ)^i.val • ∑ j : Fin (p+2), (-1 : ℚ)^j.val • F (SimplexCategory.δ j ≫ SimplexCategory.δ i) := by
    rw [map_smul,map_smul,freeSimplicialBoundary_single,map_sum]
    refine congrArg (fun t => (-1 : ℚ)^i.val • t) (Finset.sum_congr rfl (fun j _ => ?_))
    rw [map_smul,hL]
    rfl
  exact (congrArg (fun t => (-1 : ℚ)^i.val • t) h₁).trans h₂.symm

theorem carried_solve (D : ℕ → ℕ) (ε : ℚ)
    (y : ∀ p (σ : S _⦋p+1⦌), (carriedChains S A σ).X (D p))
    (x₀ : ∀ σ : S _⦋0⦌, (carriedChains S A σ).X (D 0))
    (h₁ : ∀ σ : S _⦋1⦌, ∃ b : (carriedChains S A σ).X (D 1),
      (carriedChains S A σ).d (D 1) (D 0) b=y 0 σ+ε • carriedBoundary S A 0 (D 0) x₀ σ)
    (hy : ∀ p (σ : S _⦋p+2⦌), (carriedChains S A σ).d (D (p+1)) (D p) (y (p+1) σ)+
      ε • carriedBoundary S A (p+1) (D p) (y p) σ=0)
    (hex : ∀ p (σ : S _⦋p+2⦌) (z : (carriedChains S A σ).X (D (p+1))),
      (carriedChains S A σ).d (D (p+1)) (D p) z=0 →
        ∃ b : (carriedChains S A σ).X (D (p+2)), (carriedChains S A σ).d (D (p+2)) (D (p+1)) b=z) :
    ∃ X : ∀ p (σ : S _⦋p⦌), (carriedChains S A σ).X (D p), X 0=x₀ ∧
      ∀ p (σ : S _⦋p+1⦌), (carriedChains S A σ).d (D (p+1)) (D p) (X (p+1) σ)=
        y p σ+ε • carriedBoundary S A p (D p) (X p) σ := by
  let Good (p : ℕ) (a : ∀ σ : S _⦋p⦌, (carriedChains S A σ).X (D p))
      (b : ∀ σ : S _⦋p+1⦌, (carriedChains S A σ).X (D (p+1))) : Prop :=
    ∀ σ, (carriedChains S A σ).d (D (p+1)) (D p) (b σ)=y p σ+ε • carriedBoundary S A p (D p) a σ
  have step (p : ℕ) (a) (b) (hab : Good p a b) : ∃ c, Good (p+1) b c := by
    have h (σ : S _⦋p+2⦌) : ∃ c : (carriedChains S A σ).X (D (p+2)),
        (carriedChains S A σ).d (D (p+2)) (D (p+1)) c=
          y (p+1) σ+ε • carriedBoundary S A (p+1) (D (p+1)) b σ := by
      apply hex p σ
      rw [map_add,map_smul,carriedBoundary_d]
      have he : (fun τ : S _⦋p+1⦌ => (carriedChains S A τ).d (D (p+1)) (D p) (b τ))=
          fun τ => y p τ+ε • carriedBoundary S A p (D p) a τ := funext hab
      rw [he,carriedBoundary_add S A (p+1) (D p) (y p) (fun τ => ε • carriedBoundary S A p (D p) a τ),
        carriedBoundary_smul S A (p+1) (D p) ε (fun τ => carriedBoundary S A p (D p) a τ),
        carriedBoundary_boundary,smul_zero,add_zero]
      exact hy p σ
    choose c hc using h
    exact ⟨c,hc⟩
  have start : ∃ b, Good 0 x₀ b := by
    choose b hb using h₁
    exact ⟨b,hb⟩
  let Pair (p : ℕ) := {z : (∀ σ : S _⦋p⦌, (carriedChains S A σ).X (D p)) ×
    (∀ σ : S _⦋p+1⦌, (carriedChains S A σ).X (D (p+1))) // Good p z.1 z.2}
  let G : ∀ p, Pair p := fun p => Nat.rec (motive:=Pair) ⟨(x₀,start.choose),start.choose_spec⟩
    (fun k z => ⟨(z.1.2,(step k z.1.1 z.1.2 z.2).choose),(step k z.1.1 z.1.2 z.2).choose_spec⟩) p
  refine ⟨fun p => (G p).1.1,rfl,fun p σ => ?_⟩
  exact (G p).2 σ

theorem carried_solve_bounded (D : ℕ → ℕ) (ε : ℚ) (M : ℕ)
    (y : ∀ p (σ : S _⦋p+1⦌), (carriedChains S A σ).X (D p))
    (x₀ : ∀ σ : S _⦋0⦌, (carriedChains S A σ).X (D 0))
    (h₁ : 0<M → ∀ σ : S _⦋1⦌, ∃ b : (carriedChains S A σ).X (D 1),
      (carriedChains S A σ).d (D 1) (D 0) b=y 0 σ+ε • carriedBoundary S A 0 (D 0) x₀ σ)
    (hy : ∀ p, p+2≤M → ∀ σ : S _⦋p+2⦌, (carriedChains S A σ).d (D (p+1)) (D p) (y (p+1) σ)+
      ε • carriedBoundary S A (p+1) (D p) (y p) σ=0)
    (hex : ∀ p, p+2≤M → ∀ (σ : S _⦋p+2⦌) (z : (carriedChains S A σ).X (D (p+1))),
      (carriedChains S A σ).d (D (p+1)) (D p) z=0 →
        ∃ b : (carriedChains S A σ).X (D (p+2)), (carriedChains S A σ).d (D (p+2)) (D (p+1)) b=z) :
    ∃ X : ∀ p (σ : S _⦋p⦌), (carriedChains S A σ).X (D p), X 0=x₀ ∧
      ∀ p, p<M → ∀ σ : S _⦋p+1⦌, (carriedChains S A σ).d (D (p+1)) (D p) (X (p+1) σ)=
        y p σ+ε • carriedBoundary S A p (D p) (X p) σ := by
  induction M with
  | zero =>
    exact ⟨fun p => Nat.casesOn (motive := fun p => ∀ σ : S _⦋p⦌, (carriedChains S A σ).X (D p)) p x₀
      (fun _ _ => 0),rfl,fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | succ M ih =>
    obtain ⟨X,hX₀,hX⟩ := ih (fun hM => h₁ (Nat.succ_pos M)) (fun p hp => hy p (by omega))
      (fun p hp => hex p (by omega))
    have next (σ : S _⦋M+1⦌) : ∃ c : (carriedChains S A σ).X (D (M+1)),
        (carriedChains S A σ).d (D (M+1)) (D M) c=y M σ+ε • carriedBoundary S A M (D M) (X M) σ := by
      cases M with
      | zero =>
        rw [hX₀]
        exact h₁ (Nat.succ_pos 0) σ
      | succ k =>
        apply hex k le_rfl σ
        rw [map_add,map_smul,carriedBoundary_d]
        have he : (fun τ : S _⦋k+1⦌ => (carriedChains S A τ).d (D (k+1)) (D k) (X (k+1) τ))=
            fun τ => y k τ+ε • carriedBoundary S A k (D k) (X k) τ := funext (hX k (Nat.lt_succ_self k))
        rw [he,carriedBoundary_add S A (k+1) (D k) (y k) (fun τ => ε • carriedBoundary S A k (D k) (X k) τ),
          carriedBoundary_smul S A (k+1) (D k) ε (fun τ => carriedBoundary S A k (D k) (X k) τ),
          carriedBoundary_boundary,smul_zero,add_zero]
        exact hy k le_rfl σ
    choose c hc using next
    let X' := Function.update X (M+1) c
    have hlow (p : ℕ) (hp : p≤M) : X' p=X p := Function.update_of_ne (by omega) _ _
    have htop : X' (M+1)=c := Function.update_self _ _ _
    refine ⟨X',(hlow 0 (Nat.zero_le _)).trans hX₀,fun p hp σ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
    · rw [hlow p h.le,hlow (p+1) h]
      exact hX p h σ
    · subst h
      rw [htop,hlow p le_rfl]
      exact hc σ

end Carried

def constantSimplicialMap (K : SSet.{0}) (v : K _⦋0⦌) : K ⟶ K where
  app n := TypeCat.ofHom fun _ => K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    change K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v=
      K.map g (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v)
    have h : (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ g=(SimplexCategory.const m.unop ⦋0⦌ 0).op := by
      apply Quiver.Hom.unop_inj
      exact SimplexCategory.eq_const_to_zero _
    rw [←h]
    exact ConcreteCategory.congr_hom (K.map_comp _ g) v

theorem constantSimplicialMap_face (K : SSet.{0}) (v : K _⦋0⦌) (n : ℕ) (i : Fin (n+2)) :
    K.δ i ((constantSimplicialMap K v).app (op ⦋n+1⦌) (K.map (SimplexCategory.const ⦋n+1⦌ ⦋0⦌ 0).op v))=
      K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v :=
  (ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const ⦋n+1⦌ ⦋0⦌ 0).op
    (SimplexCategory.δ i).op) v).symm.trans (by
      have h : (SimplexCategory.const ⦋n+1⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.δ i).op=
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op := by
        apply Quiver.Hom.unop_inj
        exact SimplexCategory.eq_const_to_zero _
      rw [h])

theorem constantSimplicialMap_chain (K : SSet.{0}) (v : K _⦋0⦌) (n : ℕ) (w : freeSimplicialChain K n) :
    ∃ s : ℚ, freeSimplicialMap (constantSimplicialMap K v) n w=
      Finsupp.single (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v) s := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,Finsupp.single_zero]⟩
  | add a b ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s+t,by rw [map_add,hs,ht,Finsupp.single_add]⟩
  | single x r => exact ⟨r,freeSimplicialMap_single _ _ _ _⟩

theorem constantSimplicialMap_homology (K : SSet.{0}) (v : K _⦋0⦌) (n : ℕ)
    (x : (freeSimplicialComplex K).homology (n+1)) :
    freeHomologyMap (constantSimplicialMap K v) (n+1) x=0 := by
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex K) (n+1) x
  rw [←simplicialCycleMap_class,chainClass_zero_iff_boundary]
  obtain ⟨s,hs⟩ := constantSimplicialMap_chain K v (n+1) w.1
  have hz : freeSimplicialBoundary K n (freeSimplicialMap (constantSimplicialMap K v) (n+1) w.1)=0 := by
    have h := LinearMap.mem_ker.mp (simplicialCycleMap (constantSimplicialMap K v) (n+1) w).2
    change (freeSimplicialComplex K).d (n+1) n
      (freeSimplicialMap (constantSimplicialMap K v) (n+1) w.1)=0 at h
    rw [freeSimplicialComplex_d] at h
    exact h
  have face (m : ℕ) (i : Fin (m+2)) :
      K.δ i (K.map (SimplexCategory.const ⦋m+1⦌ ⦋0⦌ 0).op v)=
        K.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op v :=
    constantSimplicialMap_face K v m i
  rw [hs,freeSimplicialBoundary_single] at hz
  simp only [face] at hz
  rw [←Finset.sum_smul,Fin.sum_neg_one_pow] at hz
  by_cases hn : Even n
  · refine ⟨Finsupp.single (K.map (SimplexCategory.const ⦋n+2⦌ ⦋0⦌ 0).op v) s,?_⟩
    change (freeSimplicialComplex K).d (n+2) (n+1)
      (Finsupp.single (K.map (SimplexCategory.const ⦋n+2⦌ ⦋0⦌ 0).op v) s)=
        freeSimplicialMap (constantSimplicialMap K v) (n+1) w.1
    rw [freeSimplicialComplex_d,hs]
    change freeSimplicialBoundary K (n+1)
      (Finsupp.single (K.map (SimplexCategory.const ⦋n+2⦌ ⦋0⦌ 0).op v) s)=_
    rw [freeSimplicialBoundary_single]
    simp only [face]
    have ho : ¬Even (n+1+2) := by
      rw [Nat.even_iff] at hn ⊢
      omega
    rw [←Finset.sum_smul,Fin.sum_neg_one_pow,ite_eq_right ho,one_smul]
  · have he : ¬Even (n+2) := by
      rw [Nat.even_iff] at hn ⊢
      omega
    rw [ite_eq_right he,one_smul,Finsupp.single_eq_zero] at hz
    refine ⟨0,?_⟩
    rw [map_zero]
    change (0 : freeSimplicialChain K (n+1))=freeSimplicialMap (constantSimplicialMap K v) (n+1) w.1
    rw [hs,hz,Finsupp.single_zero]

def SimplicialContraction (K : SSet.{0}) : Prop :=
  ∃ v : K _⦋0⦌, Nonempty (SSet.Homotopy (constantSimplicialMap K v) (𝟙 K))

theorem SimplicialContraction.cycle {K : SSet.{0}} (hK : SimplicialContraction K) (n : ℕ)
    (z : (freeSimplicialComplex K).X (n+1)) (hz : (freeSimplicialComplex K).d (n+1) n z=0) :
    ∃ b : (freeSimplicialComplex K).X (n+2), (freeSimplicialComplex K).d (n+2) (n+1) b=z := by
  obtain ⟨v,⟨H⟩⟩ := hK
  let w : simplicialCycles K (n+1) := ⟨z,LinearMap.mem_ker.mpr hz⟩
  have h : chainClass (freeSimplicialComplex K) (n+1) w=0 := by
    rw [←freeHomologyMap_id_apply K (n+1) (chainClass (freeSimplicialComplex K) (n+1) w),
      ←freeHomologyMap_homotopy H,constantSimplicialMap_homology]
  exact (chainClass_zero_iff_boundary _ _ w).mp h

theorem SimplicialContraction.vertices {K : SSet.{0}} (hK : SimplicialContraction K) (a b : K _⦋0⦌) :
    ∃ c : (freeSimplicialComplex K).X 1,
      (freeSimplicialComplex K).d 1 0 c=(Finsupp.single a 1-Finsupp.single b 1 : freeSimplicialChain K 0) := by
  obtain ⟨v,⟨H⟩⟩ := hK
  let z : freeSimplicialChain K 0 := Finsupp.single a 1-Finsupp.single b 1
  have hz : (freeSimplicialComplex K).d 0 0 z=0 := by
    rw [(freeSimplicialComplex K).shape 0 0 (by simp)]
    rfl
  let w : simplicialCycles K 0 := ⟨z,LinearMap.mem_ker.mpr hz⟩
  have hc : simplicialCycleMap (constantSimplicialMap K v) 0 w=0 := by
    apply Subtype.ext
    change freeSimplicialMap (constantSimplicialMap K v) 0 z=0
    dsimp only [z]
    rw [map_sub,freeSimplicialMap_single,freeSimplicialMap_single]
    exact sub_self _
  have h : chainClass (freeSimplicialComplex K) 0 w=0 := by
    rw [←freeHomologyMap_id_apply K 0 (chainClass (freeSimplicialComplex K) 0 w),
      ←freeHomologyMap_homotopy H,←simplicialCycleMap_class,hc,map_zero]
  exact (chainClass_zero_iff_boundary _ _ w).mp h

def standardSimplexContractionSimplex {n m : SimplexCategory} (θ : m ⟶ n)
    (e : Fin (m.len+1) →o Fin 2) : m ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun := fun j => if e j=0 then 0 else θ.toOrderHom j
      monotone' := by
        intro j k h
        have he := e.monotone h
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact Fin.zero_le _
        · rw [h₂] at he
          exact absurd (le_antisymm he (Fin.zero_le _)) h₁
        · exact θ.toOrderHom.monotone h }

theorem standardSimplex_contraction (n : SimplexCategory) :
    SimplicialContraction (SSet.stdSimplex.obj n) := by
  let v : (SSet.stdSimplex.obj n) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n 0)
  refine ⟨v,⟨
    { h :=
        { app := fun Δ => TypeCat.ofHom fun z =>
            SSet.stdSimplex.objEquiv.symm
              (standardSimplexContractionSimplex (SSet.stdSimplex.objEquiv z.1)
                (SSet.stdSimplex.asOrderHom z.2))
          naturality := fun _ _ _ => by
            apply ConcreteCategory.hom_ext
            intro z
            apply SSet.stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext
            apply OrderHom.ext
            funext j
            rfl }
      h₀ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        rfl
      h₁ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        rfl
      rel := by
        ext Δ p
        exact False.elim p.1.property }⟩⟩

def freeSimplicialFunctor : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ where
  obj := freeSimplicialComplex
  map := freeSimplicialComplexMap
  map_id := freeSimplicialComplexMap_identity
  map_comp f g := freeSimplicialComplexMap_comp _ _ _ f g

section Fibers

variable {E P : SSet.{0}} (f : E ⟶ P)

def fiberObject (x : P.Elements) : SSet.{0} where
  obj n := {z : (n.unop ⟶ x.obj.unop) × E.obj n // f.app n z.2=P.map z.1.op x.val}
  map {n m} g := TypeCat.ofHom fun z => ⟨(g.unop ≫ z.1.1,E.map g z.1.2),by
    have h₁ : f.app m (E.map g z.1.2)=P.map g (f.app n z.1.2) := NatTrans.naturality_apply f g z.1.2
    rw [h₁,z.2]
    exact (ConcreteCategory.congr_hom (P.map_comp z.1.1.op g) x.val).symm⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    refine Prod.ext (Category.id_comp _) ?_
    exact ConcreteCategory.congr_hom (E.map_id n) z.1.2
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    refine Prod.ext (Category.assoc _ _ _) ?_
    exact ConcreteCategory.congr_hom (E.map_comp g h) z.1.2

def fiberFunctor : P.Elementsᵒᵖ ⥤ SSet.{0} where
  obj x := fiberObject f x.unop
  map {x y} u :=
    { app := fun n => TypeCat.ofHom fun z => ⟨(z.1.1 ≫ u.unop.hom.unop,z.1.2),by
        have h : P.map u.unop.hom y.unop.val=x.unop.val := u.unop.map_val
        exact z.2.trans ((congrArg (ConcreteCategory.hom (P.map z.1.1.op)) h.symm).trans
          (ConcreteCategory.congr_hom (P.map_comp u.unop.hom z.1.1.op) y.unop.val).symm)⟩
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext
        intro z
        apply Subtype.ext
        exact Prod.ext (Category.assoc _ _ _) rfl }
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (Category.comp_id _) rfl
  map_comp u w := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (Category.assoc _ _ _).symm rfl

def fiberProjection (x : P.Elements) : fiberObject f x ⟶ E where
  app _ := TypeCat.ofHom fun z => z.1.2
  naturality _ _ _ := rfl

def fiberBase (x : P.Elements) : fiberObject f x ⟶ SSet.stdSimplex.obj x.obj.unop where
  app _ := TypeCat.ofHom fun z => SSet.stdSimplex.objEquiv.symm z.1.1
  naturality _ _ _ := rfl

def baseFunctor (P : SSet.{0}) : P.Elementsᵒᵖ ⥤ SSet.{0} where
  obj x := SSet.stdSimplex.obj x.unop.obj.unop
  map u := SSet.stdSimplex.map u.unop.hom.unop
  map_id _ := SSet.stdSimplex.map_id _
  map_comp _ _ := SSet.stdSimplex.map_comp _ _

def elementSimplex (x : P.Elements) : SSet.stdSimplex.obj x.obj.unop ⟶ P where
  app n := TypeCat.ofHom fun θ => P.map (SSet.stdSimplex.objEquiv θ).op x.val
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro θ
    exact ConcreteCategory.congr_hom (P.map_comp (SSet.stdSimplex.objEquiv θ).op g) x.val

theorem freeHomologyMap_bijective_of_chain_data (n : ℕ)
    (g : ∀ p, freeSimplicialChain P p →ₗ[ℚ] freeSimplicialChain E p)
    (hg : ∀ p, p≤n → ∀ c : freeSimplicialChain P (p+1),
      freeSimplicialBoundary E p (g (p+1) c)=g p (freeSimplicialBoundary P p c))
    (h : ∀ p, freeSimplicialChain P p →ₗ[ℚ] freeSimplicialChain P (p+1))
    (h' : ∀ p, freeSimplicialChain E p →ₗ[ℚ] freeSimplicialChain E (p+1))
    (hP₀ : ∀ c : freeSimplicialChain P 0, freeSimplicialMap f 0 (g 0 c)=c)
    (hP : ∀ p, p+1≤n → ∀ c : freeSimplicialChain P (p+1), freeSimplicialMap f (p+1) (g (p+1) c)=
      c+freeSimplicialBoundary P (p+1) (h (p+1) c)+h p (freeSimplicialBoundary P p c))
    (hE₀ : ∀ c : freeSimplicialChain E 0, g 0 (freeSimplicialMap f 0 c)=
      c+freeSimplicialBoundary E 0 (h' 0 c))
    (hE : ∀ p, p+1≤n → ∀ c : freeSimplicialChain E (p+1), g (p+1) (freeSimplicialMap f (p+1) c)=
      c+freeSimplicialBoundary E (p+1) (h' (p+1) c)+h' p (freeSimplicialBoundary E p c)) :
    Function.Bijective (freeHomologyMap f n) := by
  have hd (S : SSet.{0}) (m : ℕ) (c : freeSimplicialChain S (m+1)) :
      (freeSimplicialComplex S).d (m+1) m c=freeSimplicialBoundary S m c := by
    rw [freeSimplicialComplex_d]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex E) n x
    rw [←simplicialCycleMap_class,chainClass_zero_iff_boundary] at hx
    rw [chainClass_zero_iff_boundary]
    have main (m : ℕ) (hm : m=n) (v : freeSimplicialChain E m) (hv : (freeSimplicialComplex E).d m (m-1) v=0)
        (b : freeSimplicialChain P (m+1)) (hb : freeSimplicialBoundary P m b=freeSimplicialMap f m v) :
        ∃ c : freeSimplicialChain E (m+1), freeSimplicialBoundary E m c=v := by
      cases m with
      | zero =>
        refine ⟨g 1 b-h' 0 v,?_⟩
        rw [map_sub,hg 0 (Nat.zero_le _),hb,hE₀,add_sub_cancel_right]
      | succ m =>
        have hv' : freeSimplicialBoundary E m v=0 := (hd E m v).symm.trans hv
        refine ⟨g (m+2) b-h' (m+1) v,?_⟩
        rw [map_sub,hg (m+1) hm.le,hb,hE m hm.le,hv',map_zero,add_zero,add_sub_cancel_right]
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := main n rfl w.1 (LinearMap.mem_ker.mp w.2) b ((hd P n b).symm.trans hb)
    exact ⟨c,(hd E n c).trans hc⟩
  · intro x
    obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex P) n x
    have main (m : ℕ) (hm : m=n) (v : freeSimplicialChain P m) (hv : (freeSimplicialComplex P).d m (m-1) v=0) :
        (freeSimplicialComplex E).d m (m-1) (g m v)=0 ∧
          ∃ c : freeSimplicialChain P (m+1),
            freeSimplicialBoundary P m c=freeSimplicialMap f m (g m v)-v := by
      cases m with
      | zero =>
        refine ⟨?_,0,?_⟩
        · rw [(freeSimplicialComplex E).shape 0 (0-1) (by simp)]
          rfl
        · rw [map_zero,hP₀,sub_self]
      | succ m =>
        have hv' : freeSimplicialBoundary P m v=0 := (hd P m v).symm.trans hv
        refine ⟨?_,h (m+1) v,?_⟩
        · exact (hd E m _).trans ((hg m (by omega) v).trans ((congrArg (g m) hv').trans (map_zero (g m))))
        · rw [hP m hm.le,hv',map_zero,add_zero,add_sub_cancel_left]
    obtain ⟨hgw,c,hc⟩ := main n rfl w.1 (LinearMap.mem_ker.mp w.2)
    let u : simplicialCycles E n := ⟨g n w.1,LinearMap.mem_ker.mpr hgw⟩
    refine ⟨chainClass (freeSimplicialComplex E) n u,?_⟩
    rw [←simplicialCycleMap_class,←sub_eq_zero,←map_sub,chainClass_zero_iff_boundary]
    exact ⟨c,(hd P n c).trans hc⟩

theorem freeHomologyMap_bijective_of_acyclic_fibers (N n : ℕ) (hn : n<N)
    (v : ∀ x : P.Elements, (fiberObject f x) _⦋0⦌)
    (hv : ∀ (x : P.Elements) (a b : (fiberObject f x) _⦋0⦌),
      ∃ c : (freeSimplicialComplex (fiberObject f x)).X 1, (freeSimplicialComplex (fiberObject f x)).d 1 0 c=
        (Finsupp.single a 1-Finsupp.single b 1 : freeSimplicialChain (fiberObject f x) 0))
    (hf : ∀ (x : P.Elements) (j : ℕ), j+1<N → ∀ z : (freeSimplicialComplex (fiberObject f x)).X (j+1),
      (freeSimplicialComplex (fiberObject f x)).d (j+1) j z=0 →
        ∃ b : (freeSimplicialComplex (fiberObject f x)).X (j+2),
          (freeSimplicialComplex (fiberObject f x)).d (j+2) (j+1) b=z) :
    Function.Bijective (freeHomologyMap f n) := by
  let A := fiberFunctor f ⋙ freeSimplicialFunctor
  let B := baseFunctor P ⋙ freeSimplicialFunctor
  let A' := (NatTrans.mapElements f).op ⋙ A
  have hd (S : SSet.{0}) (m : ℕ) (c : freeSimplicialChain S (m+1)) :
      (freeSimplicialComplex S).d (m+1) m c=freeSimplicialBoundary S m c := by
    rw [freeSimplicialComplex_d]
    rfl
  obtain ⟨X,hX₀,hX⟩ := carried_solve_bounded P A (fun p => p) 1 (n+1) (fun _ _ => 0)
    (fun σ => (Finsupp.single (v (carriedElement P σ)) 1 :
      freeSimplicialChain (fiberObject f (carriedElement P σ)) 0))
    (fun _ σ => by
      obtain ⟨c,hc⟩ := hv (carriedElement P σ)
        ((fiberFunctor f).map (carriedFace P σ (SimplexCategory.δ 0)).op |>.app _
          (v (carriedElement P (P.δ 0 σ))))
        ((fiberFunctor f).map (carriedFace P σ (SimplexCategory.δ 1)).op |>.app _
          (v (carriedElement P (P.δ 1 σ))))
      refine ⟨c,hc.trans ?_⟩
      have hp (i : Fin 2) : carriedPush P A σ (SimplexCategory.δ i) 0
          (Finsupp.single (v (carriedElement P (P.δ i σ))) 1 :
            freeSimplicialChain (fiberObject f (carriedElement P (P.δ i σ))) 0)=
          (Finsupp.single ((fiberFunctor f).map (carriedFace P σ (SimplexCategory.δ i)).op |>.app _
            (v (carriedElement P (P.δ i σ)))) 1 :
              freeSimplicialChain (fiberObject f (carriedElement P σ)) 0) :=
        freeSimplicialMap_single _ _ _ _
      refine Eq.trans ?_ ((zero_add _).trans (one_smul ℚ _)).symm
      unfold carriedBoundary
      refine Eq.trans ?_ (Fin.sum_univ_two _).symm
      refine Eq.trans ?_ (congrArg₂ (fun (a b : freeSimplicialChain (fiberObject f (carriedElement P σ)) 0) =>
        (-1 : ℚ)^(0 : ℕ) • a+(-1 : ℚ)^(1 : ℕ) • b) (hp 0) (hp 1)).symm
      dsimp only
      rw [pow_zero,pow_one,one_smul,neg_one_smul,←sub_eq_add_neg])
    (fun p _ σ => by
      change (carriedChains P A σ).d (p+1) p 0+(1 : ℚ) • carriedBoundary P A (p+1) p (fun _ => 0) σ=0
      rw [map_zero,zero_add,one_smul]
      unfold carriedBoundary
      exact Finset.sum_eq_zero (fun i _ =>
        (congrArg _ (map_zero (carriedPush P A σ (SimplexCategory.δ i) p))).trans (smul_zero _)))
    (fun p hp σ z hz => hf (carriedElement P σ) p (by omega) z hz)
  let c (p : ℕ) (σ : P _⦋p⦌) : (carriedChains P B σ).X p :=
    freeSimplicialMap (fiberBase f (carriedElement P σ)) p (X p σ)
  let ι (p : ℕ) (σ : P _⦋p⦌) : (carriedChains P B σ).X p :=
    (Finsupp.single (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) 1 :
      freeSimplicialChain (SSet.stdSimplex.obj ⦋p⦌) p)
  have hc (p : ℕ) (hp : p<n+1) (σ : P _⦋p+1⦌) :
      (carriedChains P B σ).d (p+1) p (c (p+1) σ)=carriedBoundary P B p p (c p) σ := by
    have h₁ : (carriedChains P B σ).d (p+1) p (c (p+1) σ)=
        freeSimplicialMap (fiberBase f (carriedElement P σ)) p
          ((carriedChains P A σ).d (p+1) p (X (p+1) σ)) :=
      ConcreteCategory.congr_hom ((freeSimplicialComplexMap (fiberBase f (carriedElement P σ))).comm (p+1) p)
        (X (p+1) σ)
    rw [h₁,hX p hp,zero_add,one_smul]
    unfold carriedBoundary
    refine (map_sum (freeSimplicialMap (fiberBase f (carriedElement P σ)) p) _ _).trans
      (Finset.sum_congr rfl (fun i _ => ?_))
    refine (map_smul (freeSimplicialMap (fiberBase f (carriedElement P σ)) p) _ _).trans ?_
    congr 1
    change freeSimplicialMap (fiberBase f (carriedElement P σ)) p
        (freeSimplicialMap ((fiberFunctor f).map (carriedFace P σ (SimplexCategory.δ i)).op) p (X p (P.δ i σ)))=
      freeSimplicialMap ((baseFunctor P).map (carriedFace P σ (SimplexCategory.δ i)).op) p
        (freeSimplicialMap (fiberBase f (carriedElement P (P.δ i σ))) p (X p (P.δ i σ)))
    exact (freeSimplicialMap_comp _ _ _ _).symm.trans (freeSimplicialMap_comp
      (fiberBase f (carriedElement P (P.δ i σ))) ((baseFunctor P).map (carriedFace P σ (SimplexCategory.δ i)).op) p _)
  have hι (p : ℕ) (σ : P _⦋p+1⦌) :
      (carriedChains P B σ).d (p+1) p (ι (p+1) σ)=carriedBoundary P B p p (ι p) σ := by
    refine (hd _ p _).trans ?_
    refine (freeSimplicialBoundary_single _ _ _ _).trans ?_
    unfold carriedBoundary
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    refine Eq.trans ?_ (freeSimplicialMap_single ((baseFunctor P).map
      (carriedFace P σ (SimplexCategory.δ i)).op) p _ _).symm
    rfl
  have hc₀ (σ : P _⦋0⦌) : c 0 σ=ι 0 σ := by
    have h₀ : X 0 σ=(Finsupp.single (v (carriedElement P σ)) 1 :
        freeSimplicialChain (fiberObject f (carriedElement P σ)) 0) := congrFun hX₀ σ
    dsimp only [c,ι]
    rw [h₀]
    refine (freeSimplicialMap_single _ _ _ _).trans ?_
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
  obtain ⟨H,hH₀,hH⟩ := carried_solve_bounded P B (fun p => p+1) (-1) n
    (fun p σ => c (p+1) σ-ι (p+1) σ) (fun _ => 0)
    (fun _ σ => by
      change ∃ b : (carriedChains P B σ).X 2, (carriedChains P B σ).d 2 1 b=
        (c 1 σ-ι 1 σ)+(-1 : ℚ) • carriedBoundary P B 0 1 (fun _ => 0) σ
      have h0 : carriedBoundary P B 0 1 (fun _ => 0) σ=0 := by
        unfold carriedBoundary
        exact Finset.sum_eq_zero (fun i _ =>
          (congrArg _ (map_zero (carriedPush P B σ (SimplexCategory.δ i) 1))).trans (smul_zero _))
      rw [h0,smul_zero,add_zero]
      apply (standardSimplex_contraction ⦋1⦌).cycle 0
      change (carriedChains P B σ).d 1 0 (c 1 σ-ι 1 σ)=0
      rw [map_sub,hc 0 (Nat.succ_pos n),hι]
      have he : c 0=ι 0 := funext hc₀
      rw [he,sub_self])
    (fun p hp σ => by
      have he : carriedBoundary P B (p+1) (p+1) (fun τ => c (p+1) τ-ι (p+1) τ) σ=
          carriedBoundary P B (p+1) (p+1) (c (p+1)) σ-carriedBoundary P B (p+1) (p+1) (ι (p+1)) σ := by
        unfold carriedBoundary
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ =>
          (congrArg _ (map_sub (carriedPush P B σ (SimplexCategory.δ i) (p+1)) _ _)).trans (smul_sub _ _ _))
      change (carriedChains P B σ).d (p+2) (p+1) (c (p+2) σ-ι (p+2) σ)+
        (-1 : ℚ) • carriedBoundary P B (p+1) (p+1) (fun τ => c (p+1) τ-ι (p+1) τ) σ=0
      rw [he,map_sub,hc (p+1) (by omega),hι,neg_one_smul,add_neg_cancel])
    (fun p _ σ z hz => (standardSimplex_contraction ⦋p+2⦌).cycle (p+1) z hz)
  let κ (p : ℕ) (τ : E _⦋p⦌) : (fiberObject f (carriedElement P (f.app _ τ))) _⦋p⦌ :=
    ⟨(𝟙 _,τ),(ConcreteCategory.congr_hom (P.map_id _) (f.app _ τ)).symm⟩
  let z (p : ℕ) (τ : E _⦋p⦌) : (carriedChains E A' τ).X p :=
    show freeSimplicialChain (fiberObject f (carriedElement P (f.app _ τ))) p from
      (show freeSimplicialChain (fiberObject f (carriedElement P (f.app _ τ))) p from X p (f.app _ τ))-
        Finsupp.single (κ p τ) 1
  have hz (p : ℕ) (hp : p<n+1) (τ : E _⦋p+1⦌) :
      (carriedChains E A' τ).d (p+1) p (z (p+1) τ)=carriedBoundary E A' p p (z p) τ := by
    let σ := f.app (op ⦋p+1⦌) τ
    have h₁ : (carriedChains P A σ).d (p+1) p (X (p+1) σ)=carriedBoundary P A p p (X p) σ := by
      rw [hX p hp,zero_add,one_smul]
    have h₂ : (carriedChains P A σ).d (p+1) p (Finsupp.single (κ (p+1) τ) 1 :
        freeSimplicialChain (fiberObject f (carriedElement P σ)) (p+1))=
        ∑ i : Fin (p+2), (-1 : ℚ)^i.val • (Finsupp.single ((fiberObject f (carriedElement P σ)).δ i (κ (p+1) τ)) 1 :
          freeSimplicialChain (fiberObject f (carriedElement P σ)) p) :=
      (hd _ p _).trans (freeSimplicialBoundary_single _ _ _ _)
    refine (map_sub ((carriedChains P A σ).d (p+1) p).hom (X (p+1) σ) (Finsupp.single (κ (p+1) τ) 1 :
      freeSimplicialChain (fiberObject f (carriedElement P σ)) (p+1))).trans ?_
    refine (congrArg₂ (fun a b : (carriedChains P A σ).X p => a-b) h₁ h₂).trans ?_
    unfold carriedBoundary
    refine (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
    let w : carriedElement P σ ⟶ carriedElement P (f.app (op ⦋p⦌) (E.δ i τ)) :=
      (NatTrans.mapElements f).map (carriedFace E τ (SimplexCategory.δ i))
    have hx := carriedMap_independent P A w (carriedFace P σ (SimplexCategory.δ i)) rfl p (X p)
    have hk : ((A.map w.op).f p).hom (Finsupp.single (κ p (E.δ i τ)) 1 :
        freeSimplicialChain (fiberObject f (carriedElement P (f.app _ (E.δ i τ)))) p)=
        (Finsupp.single ((fiberObject f (carriedElement P σ)).δ i (κ (p+1) τ)) 1 :
          freeSimplicialChain (fiberObject f (carriedElement P σ)) p) := by
      refine (freeSimplicialMap_single ((fiberFunctor f).map w.op) p _ _).trans ?_
      congr 1
    exact (congrArg₂ (fun a b : (carriedChains P A σ).X p => (-1 : ℚ)^i.val • a-(-1 : ℚ)^i.val • b)
      hx.symm hk.symm).trans ((smul_sub _ _ _).symm.trans
        (congrArg (fun t : (carriedChains P A σ).X p => (-1 : ℚ)^i.val • t)
          (map_sub ((A.map w.op).f p).hom (X p (f.app _ (E.δ i τ)))
            (show (carriedChains P A (f.app (op ⦋p⦌) (E.δ i τ))).X p from
              Finsupp.single (κ p (E.δ i τ)) 1)).symm))
  have hz₀ (τ : E _⦋0⦌) : ∃ b : (carriedChains E A' τ).X 1, (carriedChains E A' τ).d 1 0 b=z 0 τ := by
    have h₀ : X 0 (f.app _ τ)=(Finsupp.single (v (carriedElement P (f.app _ τ))) 1 :
        freeSimplicialChain (fiberObject f (carriedElement P (f.app _ τ))) 0) := congrFun hX₀ _
    obtain ⟨b,hb⟩ := hv (carriedElement P (f.app _ τ)) (v _) (κ 0 τ)
    refine ⟨b,hb.trans ?_⟩
    dsimp only [z]
    rw [h₀]
  choose J₀ hJ₀ using hz₀
  obtain ⟨J,hJs,hJ⟩ := carried_solve_bounded E A' (fun p => p+1) (-1) n (fun p τ => z (p+1) τ) J₀
    (fun h0 τ => by
      apply hf (carriedElement P (f.app _ τ)) 0 (by omega)
      change (carriedChains E A' τ).d 1 0 (z 1 τ+(-1 : ℚ) • carriedBoundary E A' 0 1 J₀ τ)=0
      rw [map_add,map_smul,carriedBoundary_d,hz 0 (Nat.succ_pos n)]
      have he : (fun τ : E _⦋0⦌ => (carriedChains E A' τ).d 1 0 (J₀ τ))=z 0 := funext hJ₀
      rw [he,neg_one_smul,add_neg_cancel])
    (fun p hp τ => by rw [hz (p+1) (by omega),neg_one_smul,add_neg_cancel])
    (fun p hp τ w hw => hf (carriedElement P (f.app _ τ)) (p+1) (by omega) w hw)
  let g (p : ℕ) : freeSimplicialChain P p →ₗ[ℚ] freeSimplicialChain E p :=
    Finsupp.linearCombination ℚ (fun σ : P _⦋p⦌ =>
      freeSimplicialMap (fiberProjection f (carriedElement P σ)) p (X p σ))
  let h (p : ℕ) : freeSimplicialChain P p →ₗ[ℚ] freeSimplicialChain P (p+1) :=
    Finsupp.linearCombination ℚ (fun σ : P _⦋p⦌ =>
      freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1) (H p σ))
  let h' (p : ℕ) : freeSimplicialChain E p →ₗ[ℚ] freeSimplicialChain E (p+1) :=
    Finsupp.linearCombination ℚ (fun τ : E _⦋p⦌ =>
      freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) (p+1) (J p τ))
  have lc {α M : Type} [AddCommGroup M] [Module ℚ M] (u : α → M) (a : α) (r : ℚ) :
      Finsupp.linearCombination ℚ u (Finsupp.single a r)=r • u a :=
    Finsupp.linearCombination_single ℚ r a
  have ext_single {α M : Type} [AddCommGroup M] [Module ℚ M] (a b : (α →₀ ℚ) →ₗ[ℚ] M)
      (hab : ∀ x, a (Finsupp.single x 1)=b (Finsupp.single x 1)) (c : α →₀ ℚ) : a c=b c := by
    have he : a=b := Finsupp.lhom_ext' (fun x => LinearMap.ext_ring (hab x))
    rw [he]
  have hgX (p : ℕ) (hp : p≤n) (σ : P _⦋p+1⦌) :
      freeSimplicialBoundary E p (freeSimplicialMap (fiberProjection f (carriedElement P σ)) (p+1) (X (p+1) σ))=
        ∑ i : Fin (p+2), (-1 : ℚ)^i.val •
          freeSimplicialMap (fiberProjection f (carriedElement P (P.δ i σ))) p (X p (P.δ i σ)) := by
    refine (freeSimplicialMap_boundary (fiberProjection f (carriedElement P σ)) p (X (p+1) σ)).trans ?_
    have h₁ : freeSimplicialBoundary (fiberObject f (carriedElement P σ)) p (X (p+1) σ)=
        carriedBoundary P A p p (X p) σ :=
      (hd _ p _).symm.trans ((hX p (by omega) σ).trans (by rw [zero_add,one_smul]))
    refine (congrArg (freeSimplicialMap (fiberProjection f (carriedElement P σ)) p) h₁).trans ?_
    unfold carriedBoundary
    refine (map_sum (freeSimplicialMap (fiberProjection f (carriedElement P σ)) p) _ _).trans
      (Finset.sum_congr rfl (fun i _ => ?_))
    refine (map_smul (freeSimplicialMap (fiberProjection f (carriedElement P σ)) p) _ _).trans ?_
    congr 1
    change freeSimplicialMap (fiberProjection f (carriedElement P σ)) p
      (freeSimplicialMap ((fiberFunctor f).map (carriedFace P σ (SimplexCategory.δ i)).op) p (X p (P.δ i σ)))=
      freeSimplicialMap (fiberProjection f (carriedElement P (P.δ i σ))) p (X p (P.δ i σ))
    exact (freeSimplicialMap_comp _ _ _ _).symm
  have hg (p : ℕ) (hp : p≤n) (c : freeSimplicialChain P (p+1)) :
      freeSimplicialBoundary E p (g (p+1) c)=g p (freeSimplicialBoundary P p c) := by
    refine ext_single ((freeSimplicialBoundary E p).comp (g (p+1)))
      ((g p).comp (freeSimplicialBoundary P p)) (fun σ => ?_) c
    change freeSimplicialBoundary E p (g (p+1) (Finsupp.single σ 1))=
      g p (freeSimplicialBoundary P p (Finsupp.single σ 1))
    rw [freeSimplicialBoundary_single,map_sum]
    dsimp only [g]
    rw [lc,one_smul,hgX p hp]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,lc,one_smul])
  have hfg (p : ℕ) (σ : P _⦋p⦌) :
      freeSimplicialMap f p (g p (Finsupp.single σ 1))=
        freeSimplicialMap (elementSimplex (carriedElement P σ)) p (c p σ) := by
    dsimp only [g,c]
    rw [lc,one_smul]
    have he : fiberProjection f (carriedElement P σ) ≫ f=
        fiberBase f (carriedElement P σ) ≫ elementSimplex (carriedElement P σ) := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro w
      exact w.2
    refine (freeSimplicialMap_comp (fiberProjection f (carriedElement P σ)) f p _).symm.trans (Eq.trans ?_
      (freeSimplicialMap_comp (fiberBase f (carriedElement P σ)) (elementSimplex (carriedElement P σ)) p _))
    exact congrArg (fun φ => freeSimplicialMap φ p (X p σ)) he
  have hιs (p : ℕ) (σ : P _⦋p⦌) :
      freeSimplicialMap (elementSimplex (carriedElement P σ)) p (ι p σ)=Finsupp.single σ 1 := by
    refine (freeSimplicialMap_single _ _ _ _).trans ?_
    congr 1
    exact ConcreteCategory.congr_hom (P.map_id _) σ
  have hP₀ (w : freeSimplicialChain P 0) : freeSimplicialMap f 0 (g 0 w)=w := by
    refine ext_single ((freeSimplicialMap f 0).comp (g 0)) LinearMap.id (fun σ => ?_) w
    change freeSimplicialMap f 0 (g 0 (Finsupp.single σ 1))=Finsupp.single σ 1
    rw [hfg,hc₀,hιs]
  have hHχ (p : ℕ) (σ : P _⦋p+1⦌) (i : Fin (p+2)) :
      freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)
        (carriedPush P B σ (SimplexCategory.δ i) (p+1) (H p (P.δ i σ)))=
      freeSimplicialMap (elementSimplex (carriedElement P (P.δ i σ))) (p+1) (H p (P.δ i σ)) := by
    change freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)
      (freeSimplicialMap ((baseFunctor P).map (carriedFace P σ (SimplexCategory.δ i)).op) (p+1)
        (H p (P.δ i σ)))=_
    refine (freeSimplicialMap_comp _ _ _ _).symm.trans ?_
    have he : (baseFunctor P).map (carriedFace P σ (SimplexCategory.δ i)).op ≫
        elementSimplex (carriedElement P σ)=elementSimplex (carriedElement P (P.δ i σ)) := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro θ
      exact ConcreteCategory.congr_hom (P.map_comp (SimplexCategory.δ i).op
        (SSet.stdSimplex.objEquiv θ).op) σ
    exact congrArg (fun φ => freeSimplicialMap φ (p+1) (H p (P.δ i σ))) he
  have hH₁ (p : ℕ) (hp : p+1≤n) (σ : P _⦋p+1⦌) :
      c (p+1) σ=ι (p+1) σ+(carriedChains P B σ).d (p+2) (p+1) (H (p+1) σ)+
        carriedBoundary P B p (p+1) (H p) σ := by
    rw [hH p (by omega),neg_one_smul]
    abel
  have hP (p : ℕ) (hp : p+1≤n) (w : freeSimplicialChain P (p+1)) : freeSimplicialMap f (p+1) (g (p+1) w)=
      w+freeSimplicialBoundary P (p+1) (h (p+1) w)+h p (freeSimplicialBoundary P p w) := by
    refine ext_single ((freeSimplicialMap f (p+1)).comp (g (p+1)))
      (LinearMap.id+(freeSimplicialBoundary P (p+1)).comp (h (p+1))+
        (h p).comp (freeSimplicialBoundary P p)) (fun σ => ?_) w
    change freeSimplicialMap f (p+1) (g (p+1) (Finsupp.single σ 1))=
      Finsupp.single σ 1+freeSimplicialBoundary P (p+1) (h (p+1) (Finsupp.single σ 1))+
        h p (freeSimplicialBoundary P p (Finsupp.single σ 1))
    have h₁ : h (p+1) (Finsupp.single σ 1)=
        freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+2) (H (p+1) σ) := by
      dsimp only [h]
      rw [lc,one_smul]
    have h₂ : h p (freeSimplicialBoundary P p (Finsupp.single σ 1))=
        freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)
          (carriedBoundary P B p (p+1) (H p) σ) := by
      rw [freeSimplicialBoundary_single,map_sum]
      unfold carriedBoundary
      refine Eq.trans ?_ (map_sum (freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)) _ _).symm
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Eq.trans ?_ (map_smul (freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)) _ _).symm
      rw [hHχ]
      dsimp only [h]
      rw [map_smul,lc,one_smul]
    have h₃ : freeSimplicialBoundary P (p+1) (h (p+1) (Finsupp.single σ 1))=
        freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)
          ((carriedChains P B σ).d (p+2) (p+1) (H (p+1) σ)) := by
      rw [h₁]
      refine (freeSimplicialMap_boundary _ (p+1) _).trans ?_
      exact congrArg (freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)) (hd _ (p+1) _).symm
    rw [hfg,h₂,h₃,←hιs (p+1) σ,hH₁ p hp]
    exact (map_add (freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)) _ _).trans
      (congrArg (·+_) (map_add (freeSimplicialMap (elementSimplex (carriedElement P σ)) (p+1)) _ _))
  have hgf (p : ℕ) (τ : E _⦋p⦌) :
      g p (freeSimplicialMap f p (Finsupp.single τ 1))=Finsupp.single τ 1+
        freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) p (z p τ) := by
    rw [freeSimplicialMap_single]
    dsimp only [g,z]
    rw [lc,one_smul]
    have hk : freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) p
        (Finsupp.single (κ p τ) 1)=Finsupp.single τ 1 :=
      freeSimplicialMap_single _ _ _ _
    refine Eq.trans ?_ (congrArg (Finsupp.single τ 1+·)
      (map_sub (freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) p) _ _)).symm
    rw [hk,add_sub_cancel]
  have hE₀ (w : freeSimplicialChain E 0) : g 0 (freeSimplicialMap f 0 w)=
      w+freeSimplicialBoundary E 0 (h' 0 w) := by
    refine ext_single ((g 0).comp (freeSimplicialMap f 0))
      (LinearMap.id+(freeSimplicialBoundary E 0).comp (h' 0)) (fun τ => ?_) w
    change g 0 (freeSimplicialMap f 0 (Finsupp.single τ 1))=
      Finsupp.single τ 1+freeSimplicialBoundary E 0 (h' 0 (Finsupp.single τ 1))
    rw [hgf]
    congr 1
    dsimp only [h']
    rw [lc,one_smul]
    refine Eq.trans ?_ (freeSimplicialMap_boundary _ 0 _).symm
    have h₀ : J 0 τ=J₀ τ := congrFun hJs τ
    refine congrArg (freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) 0) ?_
    rw [h₀]
    exact (hJ₀ τ).symm.trans (hd _ 0 _)
  have hJχ (p : ℕ) (τ : E _⦋p+1⦌) (i : Fin (p+2)) :
      freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) (p+1)
        (carriedPush E A' τ (SimplexCategory.δ i) (p+1) (J p (E.δ i τ)))=
      freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ (E.δ i τ)))) (p+1) (J p (E.δ i τ)) := by
    let w : carriedElement P (f.app (op ⦋p+1⦌) τ) ⟶ carriedElement P (f.app (op ⦋p⦌) (E.δ i τ)) :=
      (NatTrans.mapElements f).map (carriedFace E τ (SimplexCategory.δ i))
    change freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) (p+1)
      (freeSimplicialMap ((fiberFunctor f).map w.op) (p+1) (J p (E.δ i τ)))=
      freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ (E.δ i τ)))) (p+1) (J p (E.δ i τ))
    exact (freeSimplicialMap_comp _ _ _ _).symm
  have hE (p : ℕ) (hp : p+1≤n) (w : freeSimplicialChain E (p+1)) : g (p+1) (freeSimplicialMap f (p+1) w)=
      w+freeSimplicialBoundary E (p+1) (h' (p+1) w)+h' p (freeSimplicialBoundary E p w) := by
    refine ext_single ((g (p+1)).comp (freeSimplicialMap f (p+1)))
      (LinearMap.id+(freeSimplicialBoundary E (p+1)).comp (h' (p+1))+
        (h' p).comp (freeSimplicialBoundary E p)) (fun τ => ?_) w
    change g (p+1) (freeSimplicialMap f (p+1) (Finsupp.single τ 1))=
      Finsupp.single τ 1+freeSimplicialBoundary E (p+1) (h' (p+1) (Finsupp.single τ 1))+
        h' p (freeSimplicialBoundary E p (Finsupp.single τ 1))
    rw [hgf,add_assoc]
    congr 1
    let π := freeSimplicialMap (fiberProjection f (carriedElement P (f.app _ τ))) (p+1)
    have h₁ : z (p+1) τ=(carriedChains E A' τ).d (p+2) (p+1) (J (p+1) τ)+
        carriedBoundary E A' p (p+1) (J p) τ := by
      rw [hJ p (by omega),neg_one_smul]
      abel
    have h₂ : freeSimplicialBoundary E (p+1) (h' (p+1) (Finsupp.single τ 1))=
        π ((carriedChains E A' τ).d (p+2) (p+1) (J (p+1) τ)) := by
      dsimp only [h']
      rw [lc,one_smul]
      refine (freeSimplicialMap_boundary _ (p+1) _).trans ?_
      exact congrArg π (hd _ (p+1) _).symm
    have h₃ : h' p (freeSimplicialBoundary E p (Finsupp.single τ 1))=
        π (carriedBoundary E A' p (p+1) (J p) τ) := by
      rw [freeSimplicialBoundary_single,map_sum]
      unfold carriedBoundary
      refine Eq.trans ?_ (map_sum π _ _).symm
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Eq.trans ?_ (map_smul π _ _).symm
      dsimp only [π]
      rw [hJχ]
      dsimp only [h']
      rw [map_smul,lc,one_smul]
    rw [h₂,h₃]
    exact (congrArg π h₁).trans (map_add π _ _)
  exact freeHomologyMap_bijective_of_chain_data f n g hg h h' hP₀ hP hE₀ hE

theorem freeHomologyMap_bijective_of_contractible_fibers
    (hf : ∀ x : P.Elements, SimplicialContraction (fiberObject f x)) (n : ℕ) :
    Function.Bijective (freeHomologyMap f n) := by
  choose v hv using fun x => hf x
  exact freeHomologyMap_bijective_of_acyclic_fibers f (n+1) n (Nat.lt_succ_self n) v
    (fun x => (hf x).vertices) (fun x j _ z hz => (hf x).cycle j z hz)

end Fibers

end Novikov.PontryaginDef
