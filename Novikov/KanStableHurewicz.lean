module

public import Novikov.KanStableStep

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

variable {X : SemiSimplexCategoryᵒᵖ ⥤ Type u}

theorem supported_eq {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f g : (α →₀ ℚ) →ₗ[ℚ] M) (s : Set α)
    (h : ∀ a ∈ s, f (Finsupp.single a 1) = g (Finsupp.single a 1)) (z : α →₀ ℚ)
    (hz : z ∈ Finsupp.supported ℚ ℚ s) : f z = g z := by
  have h' := supported_linear (f-g) s ⊥ (fun a ha => by
    rw [Submodule.mem_bot,LinearMap.sub_apply,h a ha,sub_self]) z hz
  rwa [Submodule.mem_bot,LinearMap.sub_apply,sub_eq_zero] at h'

theorem supported_map {α β : Type*} (f : (α →₀ ℚ) →ₗ[ℚ] β →₀ ℚ) (s : Set α) (t : Set β)
    (h : ∀ a ∈ s, f (Finsupp.single a 1) ∈ Finsupp.supported ℚ ℚ t) (z : α →₀ ℚ)
    (hz : z ∈ Finsupp.supported ℚ ℚ s) : f z ∈ Finsupp.supported ℚ ℚ t :=
  supported_linear f s _ h z hz

theorem supported_single {α : Type*} (s : Set α) (a : α) (h : a ∈ s) (r : ℚ) :
    Finsupp.single a r ∈ Finsupp.supported ℚ ℚ s :=
  Finsupp.single_mem_supported ℚ r h

theorem prismRight_single (s t : ℕ) (w : CellSystem X (PrismPoset s (t+1))) :
    prismRightBd s t (Finsupp.single w 1) =
      ∑ j : Fin (t+2), (-1:ℚ)^j.val • Finsupp.single (w.pull (rightFace j)) (1:ℚ) := by
  rw [prismRightBd,LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem prismLeft_single (s t : ℕ) (w : CellSystem X (PrismPoset (s+1) t)) :
    prismLeftBd s t (Finsupp.single w 1) =
      ∑ i : Fin (s+2), (-1:ℚ)^i.val • Finsupp.single (w.pull (leftFace i)) (1:ℚ) := by
  rw [prismLeftBd,LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem chainBd_single' (n : ℕ) (x : X.obj (op ⦋n+1⦌ₛ)) :
    chainBd X n (Finsupp.single x (1:ℚ)) =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val • Finsupp.single (sface X (cofaceEmb i) x) (1:ℚ) := by
  rw [chainBd_single]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem exists_missed {a n : ℕ} (e : Fin (a+1) ↪o Fin (n+2)) (h : a < n+1) :
    ∃ j, ∀ x, e x ≠ j := by
  by_contra hc
  push Not at hc
  have h' := Fintype.card_le_of_surjective e hc
  simp only [Fintype.card_fin] at h'
  omega

section Zigzag

variable (K : PointedKan X) (r : ℕ) (hred : Reduced K r) (hr : 2 ≤ r)

def InFiber (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : Prop :=
  ∀ e : Fin (r+1) ↪o Fin (n+1), homClass K r hred hr (sface X e x) = 0

theorem inBase_fiber (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) (h : InBase K r n x) :
    InFiber K r hred hr n x := fun e => by
  rw [h e,homClass_pt]

theorem inFiber_sface {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ))
    (h : InFiber K r hred hr n x) : InFiber K r hred hr m (sface X f x) := fun e => by
  rw [sface_sface]
  exact h _

def coneOp (s t : ℕ) : PrismChain X s t →ₗ[ℚ] PrismChain X s (t+1) :=
  Finsupp.lmapDomain ℚ ℚ (coneSystem K r hred hr s t)

def endOp (s : ℕ) : PrismChain X s 0 →ₗ[ℚ] PrismChain X s 0 :=
  Finsupp.lmapDomain ℚ ℚ (rowEnd K r hred hr s)

theorem coneOp_single (s t : ℕ) (w : CellSystem X (PrismPoset s t)) :
    coneOp K r hred hr s t (Finsupp.single w 1) =
      Finsupp.single (coneSystem K r hred hr s t w) 1 :=
  Finsupp.mapDomain_single

theorem coneOp_basic (s t : ℕ) (ht : t ≤ r) (z : PrismChain X s t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s t)) :
    coneOp K r hred hr s t z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s (t+1)) := by
  refine supported_map _ _ _ (fun w hw => ?_) z hz
  obtain ⟨v,hv⟩ := hw
  rw [coneOp_single]
  refine supported_single _ _ ?_ _
  exact ⟨v,(coneSystem_spec K r hred hr s t ht v w hv).1 v hv⟩

theorem coneOp_base (s t : ℕ) (ht : t ≤ r) (z : PrismChain X s t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t)) :
    coneOp K r hred hr s t z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s (t+1)) := by
  refine supported_map _ _ _ (fun w hw => ?_) z hz
  obtain ⟨v,hv⟩ := base_basic K r hred hr s t hw
  rw [coneOp_single]
  exact supported_single _ _ ((coneSystem_spec K r hred hr s t ht v w hv).2.1 hw) _

theorem prismLeft_basic (s t : ℕ) (z : PrismChain X (s+1) t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr (s+1) t)) :
    prismLeftBd s t z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s t) := by
  refine supported_map _ _ _ (fun w hw => ?_) z hz
  obtain ⟨v,hv⟩ := hw
  rw [prismLeft_single]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (supported_single _ _ (show w.pull (leftFace i) ∈ BasicSet K r hred hr s t from
      ⟨_,over_leftFace K r hred hr v w hv i⟩) _))

theorem prismLeft_base (s t : ℕ) (z : PrismChain X (s+1) t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BaseSet K r (s+1) t)) :
    prismLeftBd s t z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t) := by
  refine supported_map _ _ _ (fun w hw => ?_) z hz
  rw [prismLeft_single]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (supported_single _ _ (base_pull K r _ w hw) _))

theorem cone_identity_zero (s : ℕ) (z : PrismChain X s 0)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s 0)) :
    prismRightBd s 0 (coneOp K r hred hr s 0 z) = z - endOp K r hred hr s z := by
  refine supported_eq ((prismRightBd s 0).comp (coneOp K r hred hr s 0))
    (LinearMap.id - endOp K r hred hr s) _ (fun w hw => ?_) z hz
  obtain ⟨v,hv⟩ := hw
  have h := coneSystem_spec K r hred hr s 0 (Nat.zero_le _) v w hv
  have h0 := h.2.2.1
  have h1 : (coneSystem K r hred hr s 0 w).pull (rightFace 1) = rowEnd K r hred hr s w := h.2.2.2
  have e : endOp K r hred hr s (Finsupp.single w 1) = Finsupp.single (rowEnd K r hred hr s w) 1 :=
    Finsupp.mapDomain_single
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,coneOp_single,prismRight_single,
    Fin.sum_univ_two,h0,h1,e,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    ← sub_eq_add_neg]

theorem cone_identity_succ (s t : ℕ) (ht : t+1 ≤ r) (z : PrismChain X s (t+1))
    (hz : z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s (t+1))) :
    prismRightBd s (t+1) (coneOp K r hred hr s (t+1) z) =
      z - coneOp K r hred hr s t (prismRightBd s t z) := by
  refine supported_eq ((prismRightBd s (t+1)).comp (coneOp K r hred hr s (t+1)))
    (LinearMap.id - (coneOp K r hred hr s t).comp (prismRightBd s t)) _ (fun w hw => ?_) z hz
  obtain ⟨v,hv⟩ := hw
  have h := coneSystem_spec K r hred hr s (t+1) ht v w hv
  have h0 := h.2.2.1
  have h1 : ∀ j : Fin (t+2), (coneSystem K r hred hr s (t+1) w).pull (rightFace j.succ) =
      coneSystem K r hred hr s t (w.pull (rightFace j)) := h.2.2.2
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    coneOp_single,prismRight_single,prismRight_single,Fin.sum_univ_succ,h0,Fin.val_zero,pow_zero,
    one_smul,map_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h1,map_smul,coneOp_single,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]

theorem shuffle_base (n s t : ℕ) (z : PrismChain X s t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t)) :
    shuffleMap n s t z ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x} :=
  shuffleMap_supported n s t (BaseSet K r s t) {x | InBase K r n x} (fun _ hw c => hw n c) z hz

theorem shuffle_fiber (n s t : ℕ) (hs : s < r) (z : PrismChain X s t)
    (hz : z ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s t)) :
    shuffleMap n s t z ∈ Finsupp.supported ℚ ℚ {x | InFiber K r hred hr n x} := by
  refine shuffleMap_supported n s t (BasicSet K r hred hr s t) {x | InFiber K r hred hr n x}
    (fun w hw c e => ?_) z hz
  obtain ⟨v,hv⟩ := hw
  have e1 : w.val r (e.trans c) = sface X e (w.val n c) := w.property n r c e trivial
  rw [← e1,hv,cocyclePull,dite_eq_right]
  intro h
  have h' := Fintype.card_le_of_injective _ h.injective
  simp only [Fintype.card_fin] at h'
  omega

def LeftBase (s t : ℕ) (z : PrismChain X s t) : Prop :=
  match s, z with
  | 0, _ => True
  | s+1, z => prismLeftBd s t z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t)

def RightBase (s t : ℕ) (z : PrismChain X s t) : Prop :=
  match t, z with
  | 0, z => endOp K r hred hr s z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s 0)
  | t+1, z => prismRightBd s t z ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t)

def Reach (n : ℕ) (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ) (s t : ℕ) : Prop :=
  ∃ ζ ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr s t),
    LeftBase K r s t ζ ∧ RightBase K r hred hr s t ζ ∧
      ∃ b, ∃ c ∈ Finsupp.supported ℚ ℚ {x | InBase K r (n+1) x},
        y = shuffleMap (n+1) s t ζ + chainBd X (n+1) b + c

theorem reach_zero (n : ℕ) (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hp : Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr (n+1)) y = 0)
    (hy : chainBd X n y ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x}) :
    Reach K r hred hr n y (n+1) 0 := by
  let ζ := Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=n+1)) y
  have hrow : ∀ (m : ℕ) (x : X.obj (op ⦋m⦌ₛ)),
      Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=m)) (Finsupp.single x 1) =
        Finsupp.single (rowSystem x) 1 := fun _ _ => Finsupp.mapDomain_single
  have huniv : y ∈ Finsupp.supported ℚ ℚ (Set.univ : Set (X.obj (op ⦋n+1⦌ₛ))) := by
    rw [Finsupp.supported_univ]
    exact Submodule.mem_top
  refine ⟨ζ,?_,?_,?_,0,0,Submodule.zero_mem _,?_⟩
  · refine supported_map _ Set.univ _ (fun x _ => ?_) y huniv
    rw [hrow]
    refine supported_single _ _ ?_ _
    exact ⟨_,rowSystem_over K r hred hr x⟩
  · have h : (prismLeftBd n 0).comp (Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=n+1))) =
        (Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=n))).comp (chainBd X n) := by
      refine Finsupp.lhom_ext' (fun x => LinearMap.ext_ring ?_)
      change prismLeftBd n 0 (Finsupp.lmapDomain ℚ ℚ rowSystem (Finsupp.single x 1)) =
        Finsupp.lmapDomain ℚ ℚ rowSystem (chainBd X n (Finsupp.single x 1))
      rw [hrow,prismLeft_single,chainBd_single',map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [rowSystem_pull,map_smul,hrow]
    change prismLeftBd n 0 ζ ∈ _
    have h' : prismLeftBd n 0 ζ =
        Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=n)) (chainBd X n y) := LinearMap.congr_fun h y
    rw [h']
    refine supported_map _ _ _ (fun x hx => ?_) _ hy
    rw [hrow]
    exact supported_single _ _ (rowSystem_base K r x hx) _
  · change endOp K r hred hr (n+1) ζ ∈ _
    have e : endOp K r hred hr (n+1) ζ = Finsupp.lmapDomain ℚ ℚ
        (fun v => rowSystem (classLift K r hred hr (n+1) v))
          (Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr (n+1)) y) := by
      simp only [ζ,endOp,Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
      refine congrArg (fun f => Finsupp.mapDomain f y) (funext fun x => ?_)
      exact rowEnd_eq K r hred hr _ _ (rowSystem_over K r hred hr x)
    rw [e,hp,map_zero]
    exact Submodule.zero_mem _
  · have h : (shuffleMap (n+1) (n+1) 0).comp
        (Finsupp.lmapDomain ℚ ℚ (rowSystem (X:=X) (s:=n+1))) = LinearMap.id := by
      refine Finsupp.lhom_ext' (fun x => LinearMap.ext_ring ?_)
      change shuffleMap (n+1) (n+1) 0 (Finsupp.lmapDomain ℚ ℚ rowSystem (Finsupp.single x 1)) =
        Finsupp.single x 1
      rw [hrow,shuffleMap_row,rowSystem_top]
    have h' : shuffleMap (n+1) (n+1) 0 ζ = y := LinearMap.congr_fun h y
    rw [h',map_zero,add_zero,add_zero]

theorem reach_succ (n t s : ℕ) (ht : t ≤ r) (hs : s+1+t = n+1) (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (h : Reach K r hred hr n y (s+1) t) : Reach K r hred hr n y s (t+1) := by
  obtain ⟨ζ,hζ,hl,hrt,b,c,hc,hy⟩ := h
  let b' := coneOp K r hred hr (s+1) t ζ
  let σ : ℚ := (-1)^(s+1)
  have hσ : σ*σ = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  have hb' : b' ∈ Finsupp.supported ℚ ℚ (BasicSet K r hred hr (s+1) (t+1)) :=
    coneOp_basic K r hred hr (s+1) t ht ζ hζ
  obtain ⟨ct,hct,hdv⟩ : ∃ ct ∈ Finsupp.supported ℚ ℚ (BaseSet K r (s+1) t),
      prismRightBd (s+1) t b' = ζ - ct := by
    cases t with
    | zero => exact ⟨_,hrt,cone_identity_zero K r hred hr (s+1) ζ hζ⟩
    | succ t =>
      exact ⟨_,coneOp_base K r hred hr (s+1) t (by omega) _ hrt,
        cone_identity_succ K r hred hr (s+1) t ht ζ hζ⟩
  have hlead : prismLeftBd s t ζ ∈ Finsupp.supported ℚ ℚ (BaseSet K r s t) := hl
  have hsh := shuffleMap_boundary (X:=X) (n+1) s t (by omega) b'
  change chainBd X (n+1) (shuffleMap (n+1+1) (s+1) (t+1) b') =
    shuffleMap (n+1) s (t+1) (prismLeftBd s (t+1) b') +
      σ • shuffleMap (n+1) (s+1) t (prismRightBd (s+1) t b') at hsh
  refine ⟨(-σ) • prismLeftBd s (t+1) b',?_,?_,?_,
    σ • shuffleMap (n+1+1) (s+1) (t+1) b' + b,shuffleMap (n+1) (s+1) t ct + c,?_,?_⟩
  · exact Submodule.smul_mem _ _ (prismLeft_basic K r hred hr s (t+1) b' hb')
  · cases s with
    | zero => trivial
    | succ s =>
      change prismLeftBd s (t+1) ((-σ) • prismLeftBd (s+1) (t+1) b') ∈ _
      rw [map_smul,prismLeft_prismLeft,smul_zero]
      exact Submodule.zero_mem _
  · change prismRightBd s t ((-σ) • prismLeftBd s (t+1) b') ∈ _
    rw [map_smul,prismLeft_prismRight,hdv,map_sub]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hlead (prismLeft_base K r s t ct hct))
  · refine Submodule.add_mem _ (shuffle_base K r _ _ _ ct hct) hc
  · have hdvb : shuffleMap (n+1) (s+1) t ζ =
        shuffleMap (n+1) (s+1) t (prismRightBd (s+1) t b') + shuffleMap (n+1) (s+1) t ct := by
      rw [← map_add,hdv,sub_add_cancel]
    rw [hy,hdvb,map_add,map_smul,map_smul,hsh,smul_add,smul_smul,hσ,one_smul,neg_smul]
    abel

theorem reach (n : ℕ) (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hp : Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr (n+1)) y = 0)
    (hy : chainBd X n y ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x}) (t : ℕ) (ht : t ≤ r+1) :
    ∀ s, s+t = n+1 → Reach K r hred hr n y s t := by
  induction t with
  | zero =>
    intro s hs
    obtain rfl : s = n+1 := by omega
    exact reach_zero K r hred hr n y hp hy
  | succ t ih =>
    intro s hs
    exact reach_succ K r hred hr n t s (by omega) (by omega) y
      (ih (by omega) (s+1) (by omega))

def oneEnd (n : ℕ) : Fin (n+1) ↪o PrismPoset 1 n := (colEmb 0 n).trans (leftFace 0)

def DeformOK (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) (U : CellSystem X (PrismPoset 1 n)) : Prop :=
  (∀ l c, InFiber K r hred hr l (U.val l c)) ∧ (InBase K r n x → U ∈ BaseSet K r 1 n) ∧
    U.val n (colEmb 1 n) = x ∧ InBase K r n (U.val n (oneEnd n))

theorem ptSystem_ok (n : ℕ) (hn : n < r) (x : X.obj (op ⦋n⦌ₛ)) :
    DeformOK K r hred hr n x (ptSystem K) :=
  ⟨fun _ _ => inBase_fiber K r hred hr _ _ (inBase_pt K r _),fun _ => ptSystem_base K r _ _,
    (hred n hn x).symm,inBase_pt K r _⟩

theorem sphere_deform (x : X.obj (op ⦋r⦌ₛ)) (hx : InFiber K r hred hr r x) :
    ∃ U : CellSystem X (PrismPoset 1 r), DeformOK K r hred hr r x U ∧
      ∀ j : Fin (r+1), ∀ (l : ℕ) (c : Fin (l+1) ↪o PrismPoset 1 (r-1))
        (f : PrismPoset 1 (r-1) ↪o PrismPoset 1 r), (∀ p, (f p).2.val ≠ j.val) →
          U.val l (c.trans f) = K.pt l := by
  have hx0 : homClass K r hred hr x = 0 := by
    have h := hx (RelEmbedding.refl _)
    rwa [sface_refl] at h
  let t : Fin (r+2) → X.obj (op ⦋r⦌ₛ) := fun k => if k = Fin.last (r+1) then x else K.pt r
  obtain ⟨W,hW,hWpt⟩ : ∃ W : X.obj (op ⦋r+1⦌ₛ), (∀ k, sface X (cofaceEmb k) W = t k) ∧
      (x = K.pt r → W = K.pt (r+1)) := by
    by_cases h : x = K.pt r
    · refine ⟨K.pt (r+1),fun k => ?_,fun _ => rfl⟩
      rw [K.sface_pt]
      simp only [t,h,ite_self]
    obtain ⟨W,hW⟩ := homClass_fill K r hred hr t (by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp only [t]
      split
      · rw [hx0,smul_zero]
      · rw [homClass_pt,smul_zero])
    exact ⟨W,hW,fun h' => (h h').elim⟩
  have hE : StrictMono (fun a : Fin (r+2) =>
      ((if a.val ≤ r then 0 else 1, ⟨min a.val r,by omega⟩) : PrismPoset 1 r)) := by
    intro a b hab
    have h : a.val < b.val := hab
    have hb := b.isLt
    have ha : a.val ≤ r := by omega
    refine Prod.lt_iff.mpr ?_
    by_cases hbr : b.val ≤ r
    · refine Or.inr ⟨by simp only [ite_eq_left ha,ite_eq_left hbr,le_refl],?_⟩
      exact Fin.lt_def.mpr (by simp only; omega)
    · refine Or.inl ⟨by simp only [ite_eq_left ha,ite_eq_right hbr]; decide,?_⟩
      exact Fin.le_def.mpr (by simp only; omega)
  let E := OrderEmbedding.ofStrictMono _ hE
  have Ezero : ∀ a : Fin (r+1), E a.castSucc = (0,a) := by
    intro a
    have ha := a.isLt
    have h1 : (a.castSucc).val ≤ r := by rw [Fin.val_castSucc]; omega
    refine Prod.ext (ite_eq_left h1) (Fin.ext ?_)
    change min a.val r = a.val
    omega
  have Ecol : (cofaceEmb (Fin.last (r+1))).trans E = colEmb 1 r := by
    refine DFunLike.ext _ _ fun a => ?_
    change E ((Fin.last (r+1)).succAbove a) = (0,a)
    rw [Fin.succAbove_last]
    exact Ezero a
  have big : ∀ (l : ℕ) (g : Fin (l+1) ↪o Fin (r+2)), sface X g W ≠ K.pt l →
      ∀ a : Fin (r+1), ∃ i, g i = a.castSucc := by
    intro l g hg a
    have hl := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at hl
    by_cases h1 : l < r
    · exact (hg (hred l h1 _)).elim
    by_cases h2 : l = r
    · subst h2
      obtain ⟨k,rfl⟩ := exists_eq_coface g
      by_cases hk : k = Fin.last (l+1)
      · refine ⟨a,?_⟩
        change k.succAbove a = a.castSucc
        rw [hk,Fin.succAbove_last]
      · refine (hg ?_).elim
        rw [hW]
        exact ite_eq_right hk
    obtain rfl : l = r+1 := by omega
    exact ⟨a.castSucc,by rw [emb_self g]; rfl⟩
  have factor : ∀ (l : ℕ) (c : Fin (l+1) ↪o PrismPoset 1 r),
      (∀ a : Fin (r+1), (0,a) ∈ chainImage c) → ∃ g : Fin (l+1) ↪o Fin (r+2), g.trans E = c := by
    intro l c hc
    refine exists_emb_factor E c (fun i => ?_)
    have hi : c i ∈ chainImage c := (mem_chainImage c _).mpr ⟨i,rfl⟩
    have hlast := hc (Fin.last r)
    have hcmp : c i ≤ (0,Fin.last r) ∨ (0,Fin.last r) ≤ c i := by
      by_cases h : c i = (0,Fin.last r)
      · exact Or.inl h.le
      exact chainImage_isChain c hi hlast h
    rcases hcmp with h | h
    · refine ⟨(c i).2.castSucc,?_⟩
      rw [Ezero]
      exact Prod.ext (le_antisymm (Fin.zero_le _) h.1) rfl
    have h2 : (c i).2 = Fin.last r := le_antisymm (Fin.le_last _) h.2
    by_cases h1 : (c i).1 = 0
    · refine ⟨(c i).2.castSucc,?_⟩
      rw [Ezero]
      exact Prod.ext h1.symm rfl
    refine ⟨Fin.last (r+1),?_⟩
    have h3 : ¬(Fin.last (r+1)).val ≤ r := by rw [Fin.val_last]; omega
    refine Prod.ext ?_ ?_
    · change (if (Fin.last (r+1)).val ≤ r then (0:Fin 2) else 1) = (c i).1
      rw [ite_eq_right h3]
      have h4 : ∀ a : Fin 2, a ≠ 0 → (1:Fin 2) = a := by decide
      exact h4 _ h1
    · change (⟨min (Fin.last (r+1)).val r,_⟩ : Fin (r+1)) = (c i).2
      rw [h2]
      exact Fin.ext (min_eq_right (Nat.le_succ r))
  let val : ∀ l : ℕ, (Fin (l+1) ↪o PrismPoset 1 r) → X.obj (op ⦋l⦌ₛ) := fun l c =>
    if h : ∃ g : Fin (l+1) ↪o Fin (r+2), g.trans E = c then sface X h.choose W else K.pt l
  have valE : ∀ (l : ℕ) (g : Fin (l+1) ↪o Fin (r+2)), val l (g.trans E) = sface X g W := by
    intro l g
    have h : ∃ g' : Fin (l+1) ↪o Fin (r+2), g'.trans E = g.trans E := ⟨g,rfl⟩
    have e : h.choose = g := emb_trans_cancel E _ _ h.choose_spec
    exact (dite_eq_left h).trans (congrArg (fun g => sface X g W) e)
  have valnot : ∀ (l : ℕ) (c : Fin (l+1) ↪o PrismPoset 1 r),
      (¬∀ a : Fin (r+1), (0,a) ∈ chainImage c) → val l c = K.pt l := by
    intro l c hc
    by_cases h : ∃ g : Fin (l+1) ↪o Fin (r+2), g.trans E = c
    · obtain ⟨g,rfl⟩ := h
      rw [valE]
      by_contra hne
      refine hc (fun a => ?_)
      obtain ⟨i,hi⟩ := big l g hne a
      refine (mem_chainImage _ _).mpr ⟨i,?_⟩
      change E (g i) = (0,a)
      rw [hi,Ezero]
    · exact dite_eq_right h
  have natural : IsNatural X (fun _ => True) val := by
    intro n m c f _
    by_cases h : ∃ g : Fin (n+1) ↪o Fin (r+2), g.trans E = c
    · obtain ⟨g,rfl⟩ := h
      have e : f.trans (g.trans E) = (f.trans g).trans E := rfl
      rw [e,valE,valE,sface_sface]
    have h0 : val n c = K.pt n := dite_eq_right h
    rw [h0,K.sface_pt]
    exact valnot m _ (fun hc => h (factor n c (fun a => chainImage_trans_subset f c (hc a))))
  let U : CellSystem X (PrismPoset 1 r) := ⟨val,natural⟩
  have Wfiber : ∀ (l : ℕ) (g : Fin (l+1) ↪o Fin (r+2)), InFiber K r hred hr l (sface X g W) := by
    intro l g e
    rw [sface_sface]
    obtain ⟨k,hk⟩ := exists_eq_coface (e.trans g)
    rw [hk,hW]
    simp only [t]
    split
    · exact hx0
    · exact homClass_pt K r hred hr
  have noteE : ∀ (l : ℕ) (c : Fin (l+1) ↪o PrismPoset 1 r), InFiber K r hred hr l (val l c) := by
    intro l c
    by_cases h : ∃ g : Fin (l+1) ↪o Fin (r+2), g.trans E = c
    · obtain ⟨g,rfl⟩ := h
      rw [valE]
      exact Wfiber l g
    have h0 : val l c = K.pt l := dite_eq_right h
    rw [h0]
    exact inBase_fiber K r hred hr _ _ (inBase_pt K r _)
  refine ⟨U,⟨noteE,fun hb => ?_,?_,?_⟩,?_⟩
  · have hxpt : x = K.pt r := by
      have h := hb (RelEmbedding.refl _)
      rwa [sface_refl] at h
    intro l c
    change InBase K r l (val l c)
    by_cases h : ∃ g : Fin (l+1) ↪o Fin (r+2), g.trans E = c
    · obtain ⟨g,rfl⟩ := h
      rw [valE,hWpt hxpt,K.sface_pt]
      exact inBase_pt K r _
    have h0 : val l c = K.pt l := dite_eq_right h
    rw [h0]
    exact inBase_pt K r _
  · change val r (colEmb 1 r) = x
    rw [← Ecol,valE,hW]
    exact ite_eq_left rfl
  · have h0 : val r (oneEnd r) = K.pt r := by
      refine valnot r _ (fun h => ?_)
      obtain ⟨i,hi⟩ := (mem_chainImage _ _).mp (h 0)
      have h1 := congrArg Prod.fst hi
      change (0 : Fin 2).succAbove 0 = 0 at h1
      exact Fin.succAbove_ne 0 0 h1
    change InBase K r r (val r (oneEnd r))
    rw [h0]
    exact inBase_pt K r _
  · intro j l c f hf
    refine valnot l _ (fun h => ?_)
    obtain ⟨i,hi⟩ := (mem_chainImage _ _).mp (h j)
    exact hf (c i) (congrArg (fun p : PrismPoset 1 r => p.2.val) hi)

def deform (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : CellSystem X (PrismPoset 1 n) :=
  match n, x with
  | 0, _ => ptSystem K
  | n+1, x =>
    if n+1 < r then ptSystem K
    else if H : ∃ U : CellSystem X (PrismPoset 1 (n+1)), DeformOK K r hred hr (n+1) x U ∧
        ∀ j : Fin (n+2), U.pull (rightFace j) = deform n (sface X (cofaceEmb j) x) then H.choose
    else ptSystem K

def DeformFace (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : Prop :=
  match n, x with
  | 0, _ => True
  | n+1, x => ∀ j : Fin (n+2), (deform K r hred hr (n+1) x).pull (rightFace j) =
      deform K r hred hr n (sface X (cofaceEmb j) x)

theorem deform_low (n : ℕ) (hn : n < r) (x : X.obj (op ⦋n⦌ₛ)) :
    deform K r hred hr n x = ptSystem K := by
  cases n with
  | zero => rfl
  | succ n => exact ite_eq_left hn

theorem deform_spec (n : ℕ) : ∀ x : X.obj (op ⦋n⦌ₛ), InFiber K r hred hr n x →
    DeformOK K r hred hr n x (deform K r hred hr n x) ∧ DeformFace K r hred hr n x := by
  induction n with
  | zero =>
    intro x _
    exact ⟨ptSystem_ok K r hred hr 0 (by omega) x,trivial⟩
  | succ n ih =>
    intro x hx
    have hface : ∀ j : Fin (n+2), InFiber K r hred hr n (sface X (cofaceEmb j) x) :=
      fun j => inFiber_sface K r hred hr _ x hx
    by_cases hn : n+1 < r
    · have e : deform K r hred hr (n+1) x = ptSystem K := ite_eq_left hn
      refine ⟨e ▸ ptSystem_ok K r hred hr (n+1) hn x,fun j => ?_⟩
      rw [e,deform_low K r hred hr n (by omega)]
      rfl
    have h : ∃ U : CellSystem X (PrismPoset 1 (n+1)), DeformOK K r hred hr (n+1) x U ∧
        ∀ j : Fin (n+2), U.pull (rightFace j) = deform K r hred hr n (sface X (cofaceEmb j) x) := by
      by_cases hnr : n+1 = r
      · subst hnr
        obtain ⟨U,hU,hUf⟩ := sphere_deform K (n+1) hred hr x hx
        refine ⟨U,hU,fun j => ?_⟩
        rw [deform_low K (n+1) hred hr n (by omega)]
        refine Subtype.ext (funext fun l => funext fun c => ?_)
        exact hUf j l c (rightFace j) (fun p h => Fin.succAbove_ne j p.2 (Fin.ext h))
      have hrn : r ≤ n := by omega
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
      let g : Fin (m+3) → CellSystem X (PrismPoset 1 (m+1)) :=
        fun j => deform K r hred hr (m+1) (sface X (cofaceEmb j) x)
      have hg := fun j => ih (sface X (cofaceEmb j) x) (hface j)
      have compat := compat_succ g (fun j l k k' hkk => by
        have e1 : (g j).pull (rightFace k) = deform K r hred hr m
            (sface X (cofaceEmb k) (sface X (cofaceEmb j) x)) := (hg j).2 k
        have e2 : (g l).pull (rightFace k') = deform K r hred hr m
            (sface X (cofaceEmb k') (sface X (cofaceEmb l) x)) := (hg l).2 k'
        rw [e1,e2,sface_sface,sface_sface,hkk])
      have hz : ∀ j, (g j).val (m+1) (colEmb 1 (m+1)) = sface X (cofaceEmb j) x :=
        fun j => (hg j).1.2.2.1
      have ends : ∀ U : CellSystem X (PrismPoset 1 (m+2)), (∀ j, U.pull (rightFace j) = g j) →
          InBase K r (m+2) (U.val (m+2) (oneEnd (m+2))) := by
        intro U hU e
        obtain ⟨j,hj⟩ := exists_missed e (by omega)
        obtain ⟨e',rfl⟩ := exists_coface_factor e j hj
        have e1 : U.val r ((e'.trans (cofaceEmb j)).trans (oneEnd (m+2))) =
            sface X (e'.trans (cofaceEmb j)) (U.val (m+2) (oneEnd (m+2))) :=
          U.property (m+2) r (oneEnd (m+2)) _ trivial
        have e2 : (e'.trans (cofaceEmb j)).trans (oneEnd (m+2)) =
            (e'.trans (oneEnd (m+1))).trans (rightFace j) :=
          DFunLike.ext _ _ fun _ => rfl
        have e3 : (g j).val r (e'.trans (oneEnd (m+1))) =
            sface X e' ((g j).val (m+1) (oneEnd (m+1))) :=
          (g j).property (m+1) r (oneEnd (m+1)) e' trivial
        rw [← e1,e2]
        change (U.pull (rightFace j)).val r (e'.trans (oneEnd (m+1))) = K.pt r
        rw [hU j,e3]
        exact (hg j).1.2.2.2 e'
      by_cases hb : InBase K r (m+2) x
      · obtain ⟨U,hU,hUg,hUz⟩ := prism_fill K (baseFilling K r hred) g compat x hz
          (fun j l c => (hg j).1.2.1 (inBase_sface K r _ x hb) l c) hb
        exact ⟨U,⟨fun l c => inBase_fiber K r hred hr _ _ (hU l c),fun _ => hU,hUz,ends U hUg⟩,hUg⟩
      obtain ⟨U,hU,hUg,hUz⟩ := prism_fill K
        (cocycleFilling K r hred hr (P:=PrismPoset 1 (m+2)) (fun _ => 0)
          (fun _ => Finset.sum_eq_zero (fun _ _ => smul_zero _))) g compat x hz
        (fun j l c e => (hg j).1.1 l c e) (fun e => hx e)
      exact ⟨U,⟨fun l c e => hU l c e,fun hb' => (hb hb').elim,hUz,ends U hUg⟩,hUg⟩
    have e : deform K r hred hr (n+1) x = h.choose := (ite_eq_right hn).trans (dite_eq_left h)
    refine ⟨e ▸ h.choose_spec.1,fun j => ?_⟩
    rw [e]
    exact h.choose_spec.2 j

def deformEnd (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : X.obj (op ⦋n⦌ₛ) :=
  (deform K r hred hr n x).val n (oneEnd n)

def deformOp (n : ℕ) : (X.obj (op ⦋n⦌ₛ) →₀ ℚ) →ₗ[ℚ] (X.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :=
  (shuffleMap (n+1) 1 n).comp (Finsupp.lmapDomain ℚ ℚ (deform K r hred hr n))

theorem deformOp_single (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) :
    deformOp K r hred hr n (Finsupp.single x 1) =
      shuffleMap (n+1) 1 n (Finsupp.single (deform K r hred hr n x) 1) := by
  rw [deformOp,LinearMap.comp_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem deformOp_identity (n : ℕ) (z : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hz : z ∈ Finsupp.supported ℚ ℚ {x | InFiber K r hred hr (n+1) x}) :
    chainBd X (n+1) (deformOp K r hred hr (n+1) z) =
      Finsupp.lmapDomain ℚ ℚ (deformEnd K r hred hr (n+1)) z - z -
        deformOp K r hred hr n (chainBd X n z) := by
  refine supported_eq ((chainBd X (n+1)).comp (deformOp K r hred hr (n+1)))
    (Finsupp.lmapDomain ℚ ℚ (deformEnd K r hred hr (n+1)) - LinearMap.id -
      (deformOp K r hred hr n).comp (chainBd X n)) _ (fun x hx => ?_) z hz
  have h := deform_spec K r hred hr (n+1) x hx
  have hf : ∀ j : Fin (n+2), (deform K r hred hr (n+1) x).pull (rightFace j) =
      deform K r hred hr n (sface X (cofaceEmb j) x) := h.2
  have hsh := shuffleMap_boundary (X:=X) (n+1) 0 n (by omega)
    (Finsupp.single (deform K r hred hr (n+1) x) 1)
  have hl : shuffleMap (n+1) 0 (n+1) (prismLeftBd 0 (n+1)
      (Finsupp.single (deform K r hred hr (n+1) x) 1)) =
      Finsupp.single (deformEnd K r hred hr (n+1) x) 1 - Finsupp.single x 1 := by
    have e1 : (colEmb 0 (n+1)).trans (leftFace 1) = colEmb 1 (n+1) := by
      refine DFunLike.ext _ _ fun a => Prod.ext ?_ rfl
      change (1 : Fin 2).succAbove 0 = 0
      decide
    have e2 : ((deform K r hred hr (n+1) x).pull (leftFace 1)).val (n+1) (colEmb 0 (n+1)) = x := by
      change (deform K r hred hr (n+1) x).val (n+1) ((colEmb 0 (n+1)).trans (leftFace 1)) = x
      rw [e1]
      exact h.1.2.2.1
    rw [prismLeft_single,Fin.sum_univ_two,map_add,map_smul,map_smul,shuffleMap_col,shuffleMap_col,
      e2,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,← sub_eq_add_neg]
    rfl
  have hr' : shuffleMap (n+1) 1 n (prismRightBd 1 n
      (Finsupp.single (deform K r hred hr (n+1) x) 1)) =
      deformOp K r hred hr n (chainBd X n (Finsupp.single x 1)) := by
    rw [prismRight_single,chainBd_single',map_sum,map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul,map_smul,hf,deformOp_single]
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,deformOp_single,hsh,hl,hr',zero_add,pow_one,neg_one_smul,
    ← sub_eq_add_neg,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem deformOp_base (n : ℕ) (z : X.obj (op ⦋n⦌ₛ) →₀ ℚ)
    (hz : z ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x}) :
    deformOp K r hred hr n z ∈ Finsupp.supported ℚ ℚ {x | InBase K r (n+1) x} := by
  refine supported_map _ _ _ (fun x hx => ?_) z hz
  rw [deformOp_single]
  refine shuffle_base K r _ _ _ _ (supported_single _ _ ?_ _)
  exact (deform_spec K r hred hr n x (inBase_fiber K r hred hr n x hx)).1.2.1 hx

theorem classMap_augment (n : ℕ) (z : X.obj (op ⦋n⦌ₛ) →₀ ℚ)
    (hz : z ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x}) :
    Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr n) z =
      Finsupp.linearCombination ℚ (fun _ => (1:ℚ)) z •
        Finsupp.single (emZero K r hred hr n) 1 := by
  refine supported_eq (Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr n))
    ((Finsupp.linearCombination ℚ (fun _ => (1:ℚ))).smulRight
      (Finsupp.single (emZero K r hred hr n) 1)) _ (fun x hx => ?_) z hz
  rw [LinearMap.smulRight_apply,Finsupp.linearCombination_single,one_smul,one_smul,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,classMap_inBase K r hred hr n x hx]

theorem chainBd_emZero (m : ℕ) :
    chainBd (cocycleFunctor (HomGroup K r hred hr) r) m
        (Finsupp.single (emZero K r hred hr (m+1)) 1) =
      (if Even m then (0:ℚ) else 1) • Finsupp.single (emZero K r hred hr m) 1 := by
  have h : ∑ i : Fin (m+2), (-1:ℚ)^i.val = if Even m then (0:ℚ) else 1 := by
    rw [Fin.sum_neg_one_pow]
    simp only [Nat.even_add,even_two,iff_true]
  rw [chainBd_single',← h,Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sface_emZero]

include hred hr in
theorem stable_step (hEM : StableExactness.{u}) (n : ℕ) (hrn : r ≤ n) (hn : n+1 < 2*r)
    (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hy : chainBd X n y ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x}) :
    ∃ y' ∈ Finsupp.supported ℚ ℚ {x | InBase K r (n+1) x},
      ∃ w, y - y' = chainBd X (n+1) w := by
  let Y := cocycleFunctor (HomGroup K r hred hr) r
  let p : ∀ m, (X.obj (op ⦋m⦌ₛ) →₀ ℚ) →ₗ[ℚ] (Y.obj (op ⦋m⦌ₛ) →₀ ℚ) :=
    fun m => Finsupp.lmapDomain ℚ ℚ (classMap K r hred hr m)
  have pbd : ∀ (m : ℕ) (z : X.obj (op ⦋m+1⦌ₛ) →₀ ℚ),
      chainBd Y m (p (m+1) z) = p m (chainBd X m z) := fun m z =>
    chainBd_mapDomain (X:=X) (Y:=Y) (classMap K r hred hr)
      (fun _ _ f x => classMap_sface K r hred hr f x) m z
  let a := Finsupp.linearCombination ℚ (fun _ => (1:ℚ)) (chainBd X n y)
  let e : ∀ m, Y.obj (op ⦋m⦌ₛ) →₀ ℚ := fun m => Finsupp.single (emZero K r hred hr m) 1
  have hpd : chainBd Y n (p (n+1) y) = a • e n := by
    rw [pbd]
    exact classMap_augment K r hred hr n _ hy
  have he : ∀ m, chainBd Y m (e (m+1)) = (if Even m then (0:ℚ) else 1) • e m :=
    chainBd_emZero K r hred hr
  have ha : a * (if Even n then (0:ℚ) else 1) = a := by
    by_cases h : Even n
    swap
    · rw [ite_eq_right h,mul_one]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hm : ¬Even m := Nat.even_add_one.mp h
    have h0 := chainBd_chainBd Y m (p (m+1+1) y)
    rw [hpd,map_smul,he,ite_eq_right hm,one_smul] at h0
    have ha0 : a = 0 := by
      refine (smul_eq_zero.mp h0).resolve_right (fun h => ?_)
      exact one_ne_zero (Finsupp.single_eq_zero.mp h)
    rw [ha0,zero_mul]
  have hz : chainBd Y n (p (n+1) y - a • e (n+1)) = 0 := by
    rw [map_sub,map_smul,hpd,he,smul_smul,ha,sub_self]
  obtain ⟨w0,hw0⟩ := hEM (HomGroup K r hred hr) r n hr hrn hn _ hz
  let lw := Finsupp.lmapDomain ℚ ℚ (classLift K r hred hr (n+2)) w0
  have hplw : p (n+2) lw = w0 := by
    simp only [p,lw,Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
    have h : classMap K r hred hr (n+2) ∘ classLift K r hred hr (n+2) = id :=
      funext (classMap_lift K r hred hr (n+2))
    rw [h,Finsupp.mapDomain_id]
  let q : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ := Finsupp.single (K.pt (n+1)) 1
  let y1 := y - chainBd X (n+1) lw - a • q
  have hpq : p (n+1) q = e (n+1) := by
    simp only [p,q,e,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [classMap_inBase K r hred hr _ _ (inBase_pt K r _)]
  have hp1 : p (n+1) y1 = 0 := by
    simp only [y1,map_sub,map_smul]
    rw [← pbd (n+1) lw,hplw,hw0,hpq]
    abel
  have hq : chainBd X n q ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x} := by
    rw [chainBd_single']
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (supported_single _ _ ?_ _))
    change InBase K r n (sface X (cofaceEmb i) (K.pt (n+1)))
    rw [K.sface_pt]
    exact inBase_pt K r _
  have hy1 : chainBd X n y1 ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x} := by
    simp only [y1,map_sub,map_smul,chainBd_chainBd,sub_zero]
    exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hq)
  obtain ⟨ζ,hζ,hl,hrt,b,c,hc,h1⟩ :=
    reach K r hred hr n y1 hp1 hy1 (r+1) le_rfl (n-r) (by omega)
  let z := shuffleMap (n+1) (n-r) (r+1) ζ
  have hzf : z ∈ Finsupp.supported ℚ ℚ {x | InFiber K r hred hr (n+1) x} :=
    shuffle_fiber K r hred hr _ _ _ (by omega) ζ hζ
  have hzd : chainBd X n z ∈ Finsupp.supported ℚ ℚ {x | InBase K r n x} := by
    have key : ∀ (s : ℕ), s+(r+1) = n+1 → ∀ ζ : PrismChain X s (r+1),
        LeftBase K r s (r+1) ζ → RightBase K r hred hr s (r+1) ζ →
          chainBd X n (shuffleMap (n+1) s (r+1) ζ) ∈
            Finsupp.supported ℚ ℚ {x | InBase K r n x} := by
      intro s hs ζ hl hrt
      have hv : prismRightBd s r ζ ∈ Finsupp.supported ℚ ℚ (BaseSet K r s r) := hrt
      cases s with
      | zero =>
        rw [shuffleMap_boundary_right n r (by omega) ζ]
        exact shuffle_base K r _ _ _ _ hv
      | succ s =>
        have hh : prismLeftBd s (r+1) ζ ∈ Finsupp.supported ℚ ℚ (BaseSet K r s (r+1)) := hl
        rw [shuffleMap_boundary n s r (by omega) ζ]
        exact Submodule.add_mem _ (shuffle_base K r _ _ _ _ hh)
          (Submodule.smul_mem _ _ (shuffle_base K r _ _ _ _ hv))
    exact key (n-r) (by omega) ζ hl hrt
  have hid := deformOp_identity K r hred hr n z hzf
  let g := Finsupp.lmapDomain ℚ ℚ (deformEnd K r hred hr (n+1)) z
  let h := deformOp K r hred hr n (chainBd X n z)
  have hg : g ∈ Finsupp.supported ℚ ℚ {x | InBase K r (n+1) x} :=
    supported_lmapDomain _ _ _ (fun x hx => (deform_spec K r hred hr (n+1) x hx).1.2.2.2) z hzf
  refine ⟨a • q + g - h + c,?_,lw + b - deformOp K r hred hr (n+1) z,?_⟩
  · refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (supported_single _ _ (inBase_pt K r _) _)) hg) ?_) hc
    exact deformOp_base K r hred hr n _ hzd
  · have hy' : y = z + chainBd X (n+1) b + c + chainBd X (n+1) lw + a • q := by
      change y1 = z + chainBd X (n+1) b + c at h1
      rw [← h1]
      simp only [y1]
      abel
    rw [map_sub,map_add,hid]
    change y - (a • q + g - h + c) = chainBd X (n+1) lw + chainBd X (n+1) b - (g - z - h)
    rw [hy']
    abel

end Zigzag

def Vanishes (K : PointedKan X) (r n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : Prop :=
  ∀ m < r, ∀ f : Fin (m+1) ↪o Fin (n+1), sface X f x = K.pt m

theorem vanishes_pt (K : PointedKan X) (r n : ℕ) : Vanishes K r n (K.pt n) :=
  fun _ _ _ => K.sface_pt _ _ _

theorem vanishes_sface (K : PointedKan X) (r : ℕ) {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1))
    (x : X.obj (op ⦋n⦌ₛ)) (h : Vanishes K r n x) : Vanishes K r m (sface X f x) :=
  fun l hl g => by
    rw [sface_sface]
    exact h l hl _

theorem vanishes_mono (K : PointedKan X) {r t n : ℕ} (h : t ≤ r) (x : X.obj (op ⦋n⦌ₛ))
    (hx : Vanishes K r n x) : Vanishes K t n x :=
  fun l hl f => hx l (lt_of_lt_of_le hl h) f

def vanishSub (K : PointedKan X) (r : ℕ) : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := {x : X.obj (op ⦋n.unop.len⦌ₛ) // Vanishes K r n.unop.len x}
  map f := TypeCat.ofHom fun x => ⟨sface X (SemiSimplexCategory.homEquiv f.unop) x.val,
    vanishes_sface K r _ _ x.property⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun x => Subtype.ext ?_)
    change sface X (SemiSimplexCategory.homEquiv (𝟙 n.unop)) x.val = x.val
    rw [SemiSimplexCategory.homEquiv_id]
    exact sface_refl X x.val
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun x => Subtype.ext ?_)
    change sface X (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)) x.val =
      sface X (SemiSimplexCategory.homEquiv g.unop)
        (sface X (SemiSimplexCategory.homEquiv f.unop) x.val)
    rw [SemiSimplexCategory.homEquiv_comp]
    exact (sface_sface X _ _ x.val).symm

theorem sface_vanishSub (K : PointedKan X) (r : ℕ) {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1))
    (x : (vanishSub K r).obj (op ⦋n⦌ₛ)) :
    (sface (vanishSub K r) f x).val = sface X f x.val := by
  change sface X (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm f)) x.val = _
  rw [Equiv.apply_symm_apply]

def vanishKan (K : PointedKan X) (r : ℕ) : PointedKan (vanishSub K r) where
  pt n := ⟨K.pt n,vanishes_pt K r n⟩
  sface_pt n m f := Subtype.ext ((sface_vanishSub K r f _).trans (K.sface_pt _ _ _))
  kan n i y hy := by
    by_cases h : n < r
    · refine ⟨⟨K.pt (n+1),vanishes_pt K r _⟩,fun j _ => Subtype.ext
        ((sface_vanishSub K r _ _).trans ((K.sface_pt _ _ _).trans ?_))⟩
      have h' := (y j).property n h (RelEmbedding.refl _)
      rw [sface_refl] at h'
      exact h'.symm
    obtain ⟨x,hx⟩ := K.kan n i (fun j => (y j).val) (fun j l hj hl m f g hfg => by
      exact (sface_vanishSub K r f _).symm.trans
        ((congrArg Subtype.val (hy j l hj hl m f g hfg)).trans (sface_vanishSub K r g _)))
    have hv : Vanishes K r (n+1) x := by
      intro m hm f
      obtain ⟨j,hj,hfj⟩ := exists_missed_ne f (by omega : m < n) i
      obtain ⟨f',rfl⟩ := exists_coface_factor f j hfj
      rw [← sface_sface,hx j hj]
      exact (y j).property m hm f'
    exact ⟨⟨x,hv⟩,fun j hj => Subtype.ext ((sface_vanishSub K r _ _).trans (hx j hj))⟩

theorem vanishKan_reduced (K : PointedKan X) (r : ℕ) : Reduced (vanishKan K r) r := by
  intro n hn x
  refine Subtype.ext ?_
  have h := x.property n hn (RelEmbedding.refl _)
  rw [sface_refl] at h
  exact h

theorem stable_iterate (hEM : StableExactness.{u}) (K : PointedKan X) (n t : ℕ) (ht : t ≤ n+1)
    (r : ℕ) (hr : 2 ≤ r) (hm : n+1 < 2*r) (y : X.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hy : y ∈ Finsupp.supported ℚ ℚ {x | Vanishes K r (n+1) x})
    (hdy : chainBd X n y ∈ Finsupp.supported ℚ ℚ {x | Vanishes K t n x}) :
    ∃ y' ∈ Finsupp.supported ℚ ℚ {x | Vanishes K t (n+1) x},
      ∃ w, y - y' = chainBd X (n+1) w := by
  induction hd : t-r generalizing r y with
  | zero =>
    have htr : t ≤ r := by omega
    refine ⟨y,?_,0,by rw [sub_self,map_zero]⟩
    exact Finsupp.supported_mono (fun x hx => vanishes_mono K htr x hx) hy
  | succ d ih =>
    have hrt : r < t := by omega
    let Z := vanishSub K r
    let ι : ∀ m, Z.obj (op ⦋m⦌ₛ) → X.obj (op ⦋m⦌ₛ) := fun _ x => x.val
    have ιbd : ∀ (m : ℕ) (z : Z.obj (op ⦋m+1⦌ₛ) →₀ ℚ),
        chainBd X m (Finsupp.lmapDomain ℚ ℚ (ι (m+1)) z) =
          Finsupp.lmapDomain ℚ ℚ (ι m) (chainBd Z m z) := fun m z =>
      chainBd_mapDomain (X:=Z) (Y:=X) ι (fun _ _ f x => sface_vanishSub K r f x) m z
    have ιinj : ∀ m, Function.Injective (ι m) := fun _ => Subtype.val_injective
    let y0 : Z.obj (op ⦋n+1⦌ₛ) →₀ ℚ := y.comapDomain (ι (n+1)) (ιinj _).injOn
    have hy0 : Finsupp.lmapDomain ℚ ℚ (ι (n+1)) y0 = y := by
      refine Finsupp.mapDomain_comapDomain (ι (n+1)) (ιinj _) y (fun x hx => ?_)
      exact ⟨⟨x,(Finsupp.mem_supported ℚ y).mp hy hx⟩,rfl⟩
    have hdy0 : chainBd Z n y0 ∈
        Finsupp.supported ℚ ℚ {x | InBase (vanishKan K r) r n x} := by
      rw [Finsupp.mem_supported]
      intro x hx e
      have h1 : x.val ∈ (chainBd X n y).support := by
        rw [Finset.mem_coe,Finsupp.mem_support_iff] at hx
        rw [Finsupp.mem_support_iff,← hy0,ιbd,Finsupp.lmapDomain_apply,show x.val = ι n x from rfl,
          Finsupp.mapDomain_apply_of_injective (ιinj n)]
        exact hx
      have h2 := (Finsupp.mem_supported ℚ _).mp hdy h1
      refine Subtype.ext ?_
      rw [sface_vanishSub]
      exact h2 r hrt e
    obtain ⟨y0',hy0',w0,hw0⟩ := stable_step (vanishKan K r) r (vanishKan_reduced K r) hr hEM n
      (by omega) hm y0 hdy0
    let y1 := Finsupp.lmapDomain ℚ ℚ (ι (n+1)) y0'
    let w1 := Finsupp.lmapDomain ℚ ℚ (ι (n+2)) w0
    have h1 : y - y1 = chainBd X (n+1) w1 := by
      rw [← hy0]
      change Finsupp.lmapDomain ℚ ℚ (ι (n+1)) y0 - Finsupp.lmapDomain ℚ ℚ (ι (n+1)) y0' = _
      rw [← map_sub,hw0,← ιbd]
    have hy1 : y1 ∈ Finsupp.supported ℚ ℚ {x | Vanishes K (r+1) (n+1) x} := by
      refine supported_lmapDomain _ {x | InBase (vanishKan K r) r (n+1) x} _ (fun x hx => ?_) _ hy0'
      intro m hm' f
      by_cases hmr : m < r
      · exact x.property m hmr f
      obtain rfl : m = r := by omega
      have h := congrArg Subtype.val (hx f)
      rwa [sface_vanishSub] at h
    have hdy1 : chainBd X n y1 ∈ Finsupp.supported ℚ ℚ {x | Vanishes K t n x} := by
      have e : y1 = y - chainBd X (n+1) w1 := by
        rw [← h1]
        abel
      rw [e,map_sub,chainBd_chainBd,sub_zero]
      exact hdy
    obtain ⟨y',hy',w',hw'⟩ := ih (r+1) (by omega) (by omega) y1 hy1 hdy1 (by omega)
    refine ⟨y',hy',w1+w',?_⟩
    rw [map_add,← h1,← hw']
    abel

end Novikov
