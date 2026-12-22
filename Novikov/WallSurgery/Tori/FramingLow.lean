module

public import Novikov.WallSurgery.Tori.FramingOn
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Tori.FramingTransport

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube Surgery HandleSphere
  handlePoint rimPoint)

universe u v

def scaleAt {n : ℕ} (k : Fin n) (r : ℝ) (hr : r ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (if i = k then r else 1)
    (by split_ifs; exacts [hr, one_ne_zero])).toContinuousLinearEquiv

theorem scaleAt_apply {n : ℕ} (k : Fin n) (r : ℝ) (hr : r ≠ 0) (c : Fin n → ℝ) (i : Fin n) :
    scaleAt k r hr c i = (if i = k then r else 1) * c i :=
  rfl

theorem mfderiv_prodSlice {E H E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {Q V W : Type*}
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [TopologicalSpace V]
    [ChartedSpace H V] [IsManifold I ∞ V] [TopologicalSpace W] [ChartedSpace H'' W]
    [IsManifold K ∞ W] (U : Opens (V × unitInterval)) (j : Q → V) (t : unitInterval) (F : U → W)
    (h : ∀ q, (j q, t) ∈ U) (q : Q) (hj : ContMDiffAt I I ∞ j q)
    (hF : MDifferentiableAt (I.prod (𝓡∂ 1)) K F ⟨(j q, t), h q⟩) (v : E) :
    (show E'' from mfderiv I K (fun q => F ⟨(j q, t), h q⟩) q v) =
      mfderiv (I.prod (𝓡∂ 1)) K F ⟨(j q, t), h q⟩
        (show E × EuclideanSpace ℝ (Fin 1) from (mfderiv I I j q v, 0)) := by
  have hp : ContMDiffAt I (I.prod (𝓡∂ 1)) ∞ (fun q => (j q, t)) q :=
    hj.prodMk contMDiffAt_const
  have hg : ContMDiffAt I (I.prod (𝓡∂ 1)) ∞ (fun q => (⟨(j q, t), h q⟩ : U)) q := by
    rw [contMDiffAt_iff] at hp ⊢
    exact ⟨hp.1.codRestrict h, hp.2⟩
  have hgd := hg.mdifferentiableAt (by simp)
  have h₁ : mfderiv I (I.prod (𝓡∂ 1)) (fun q => (⟨(j q, t), h q⟩ : U)) q =
      mfderiv I (I.prod (𝓡∂ 1)) (fun q => (j q, t)) q := by
    have hv : MDifferentiableAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1))
        (Subtype.val : U → V × unitInterval) ⟨(j q, t), h q⟩ :=
      contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have h₂ := mfderiv_comp q hv hgd
    rw [mfderiv_opens_val] at h₂
    exact h₂.symm
  have h₃ := mfderiv_prodMk (hj.mdifferentiableAt (by simp))
    (mdifferentiableAt_const (I := I) (I' := 𝓡∂ 1) (c := t) (x := q))
  rw [mfderiv_const] at h₃
  have h₄ := DFunLike.congr_fun (mfderiv_comp q hF hgd) v
  refine h₄.trans ?_
  change mfderiv (I.prod (𝓡∂ 1)) K F ⟨(j q, t), h q⟩
    (mfderiv I (I.prod (𝓡∂ 1)) (fun q => (⟨(j q, t), h q⟩ : U)) q v) = _
  rw [h₁, h₃]
  rfl

theorem appendStab_eq_finAppend (s j : ℕ) (x : Fin s → ℝ) (y : Fin j → ℝ) :
    appendStab s j (x, y) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [appendStab]

def blockSwap (a b c : ℕ) : Fin (a + b + c) ≃ Fin (a + c + b) :=
  finSumFinEquiv.symm.trans <| (finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <| ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans <| (finSumFinEquiv.sumCongr (Equiv.refl _)).trans
        finSumFinEquiv

def coordSwap (a b c : ℕ) : (Fin (a + b + c) → ℝ) ≃L[ℝ] (Fin (a + c + b) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (blockSwap a b c).symm).toContinuousLinearEquiv

theorem coordSwap_append (a b c : ℕ) (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ) :
    coordSwap a b c (appendStab (a + b) c (appendStab a b (x, y), z)) =
      appendStab (a + c) b (appendStab a c (x, z), y) := by
  simp only [appendStab_eq_finAppend]
  funext i
  obtain ⟨j, rfl⟩ := (blockSwap a b c).surjective i
  change Fin.append (Fin.append x y) z ((blockSwap a b c).symm (blockSwap a b c j)) = _
  rw [Equiv.symm_apply_apply]
  refine Fin.addCases (fun k => ?_) (fun m => ?_) j
  · refine Fin.addCases (fun l => ?_) (fun r => ?_) k
    · have e : blockSwap a b c (Fin.castAdd c (Fin.castAdd b l)) =
          Fin.castAdd b (Fin.castAdd c l) := by
        simp [blockSwap]
      rw [e]
      simp only [Fin.append_left]
    · have e : blockSwap a b c (Fin.castAdd c (Fin.natAdd a r)) = Fin.natAdd (a + c) r := by
        simp [blockSwap]
      rw [e]
      simp only [Fin.append_left, Fin.append_right]
  · have e : blockSwap a b c (Fin.natAdd (a + b) m) = Fin.castAdd b (Fin.natAdd a m) := by
      simp [blockSwap]
    rw [e]
    simp only [Fin.append_left, Fin.append_right]

section LowMap

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {t s : ℕ}

def lowMap (h : t ≤ s) (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) :
    (V × W × (Fin s → ℝ)) →L[ℝ] V × W × (Fin s → ℝ) :=
  let tail : (V × W × (Fin s → ℝ)) →L[ℝ] (Fin s → ℝ) :=
    (ContinuousLinearMap.snd ℝ W _).comp (ContinuousLinearMap.snd ℝ V _)
  let z : (V × W × (Fin s → ℝ)) →L[ℝ] V × W × (Fin t → ℝ) :=
    B.comp ((ContinuousLinearMap.fst ℝ V _).prod
      (((ContinuousLinearMap.fst ℝ W _).comp (ContinuousLinearMap.snd ℝ V _)).prod
        ((ContinuousLinearMap.pi fun i : Fin t =>
          ContinuousLinearMap.proj (Fin.castLE h i)).comp tail)))
  ((ContinuousLinearMap.fst ℝ V _).comp z).prod
    (((ContinuousLinearMap.fst ℝ W _).comp ((ContinuousLinearMap.snd ℝ V _).comp z)).prod
      (ContinuousLinearMap.pi fun i : Fin s =>
        if hi : (i : ℕ) < t then (ContinuousLinearMap.proj ⟨i, hi⟩).comp
          ((ContinuousLinearMap.snd ℝ W _).comp ((ContinuousLinearMap.snd ℝ V _).comp z))
        else (ContinuousLinearMap.proj i).comp tail))

theorem lowMap_apply (h : t ≤ s) (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ))
    (v : V) (w : W) (c : Fin s → ℝ) :
    lowMap h B (v, w, c) = ((B (v, w, c ∘ Fin.castLE h)).1, (B (v, w, c ∘ Fin.castLE h)).2.1,
      fun i : Fin s => if hi : (i : ℕ) < t then (B (v, w, c ∘ Fin.castLE h)).2.2 ⟨i, hi⟩
        else c i) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp only [lowMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem lowMap_comp (h : t ≤ s) (B B' : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) :
    lowMap h (B.comp B') = (lowMap h B).comp (lowMap h B') := by
  refine ContinuousLinearMap.ext fun ⟨v, w, c⟩ => ?_
  have e : ∀ z : Fin t → ℝ,
      (fun i : Fin s => if hi : (i : ℕ) < t then z ⟨i, hi⟩ else c i) ∘ Fin.castLE h = z :=
    fun z => funext fun i => dite_eq_left (show ((Fin.castLE h i : Fin s) : ℕ) < t from i.2)
  rw [ContinuousLinearMap.comp_apply, lowMap_apply, lowMap_apply, lowMap_apply, e]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  dsimp only [ContinuousLinearMap.comp_apply]
  split_ifs <;> rfl

theorem lowMap_id (h : t ≤ s) :
    lowMap h (ContinuousLinearMap.id ℝ (V × W × (Fin t → ℝ))) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun ⟨v, w, c⟩ => ?_
  rw [lowMap_apply]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change (if hi : (i : ℕ) < t then c (Fin.castLE h ⟨i, hi⟩) else c i) = c i
  split_ifs <;> rfl

theorem bijective_lowMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (h : t ≤ s)
    {B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)} (hB : Bijective B) :
    Bijective (lowMap h B) := by
  let e := (LinearEquiv.ofBijective B.toLinearMap hB).toContinuousLinearEquiv
  have h₁ : (e.symm : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)).comp B =
      ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun z => e.symm_apply_apply z
  have h₂ : B.comp (e.symm : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) =
      ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun z => e.apply_symm_apply z
  refine bijective_iff_has_inverse.2
    ⟨lowMap h (e.symm : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)), fun z => ?_,
      fun z => ?_⟩
  · rw [← ContinuousLinearMap.comp_apply, ← lowMap_comp, h₁, lowMap_id]
    rfl
  · rw [← ContinuousLinearMap.comp_apply, ← lowMap_comp, h₂, lowMap_id]
    rfl

theorem continuous_lowMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (h : t ≤ s)
    {Y : Type*} [TopologicalSpace Y]
    {B : Y → (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)} (hB : Continuous B) :
    Continuous fun y => lowMap h (B y) := by
  refine continuous_clm_apply.2 fun ⟨v, w, c⟩ => ?_
  simp only [lowMap_apply]
  have hz : Continuous fun y => B y (v, w, c ∘ Fin.castLE h) := hB.clm_apply continuous_const
  refine hz.fst.prodMk (hz.snd.fst.prodMk (continuous_pi fun i => ?_))
  by_cases hi : (i : ℕ) < t
  · simp only [dite_eq_left hi]
    exact (continuous_apply _).comp hz.snd.snd
  · simp only [dite_eq_right hi]
    exact continuous_const

theorem lowMap_append (k : ℕ) (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) (v : V)
    (w : W) (c : Fin t → ℝ) (d : Fin k → ℝ) :
    lowMap (Nat.le_add_right t k) B (v, w, appendStab t k (c, d)) =
      ((B (v, w, c)).1, (B (v, w, c)).2.1, appendStab t k ((B (v, w, c)).2.2, d)) := by
  have e : appendStab t k (c, d) ∘ Fin.castLE (Nat.le_add_right t k) = c := by
    rw [appendStab_eq_finAppend]
    exact funext fun i => Fin.append_left c d i
  rw [lowMap_apply, e]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp only [appendStab_eq_finAppend]
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact dite_eq_left l.2
  · rw [Fin.append_right, Fin.append_right]
    exact dite_eq_right (show ¬((Fin.natAdd t r : Fin (t + k)) : ℕ) < t by simp)

theorem lowMap_snoc (h : t ≤ s) (h' : t ≤ s + 1)
    (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) (v : V) (w : W) (c : Fin s → ℝ)
    (a : ℝ) :
    lowMap h' B (v, w, Fin.snoc (α := fun _ => ℝ) c a) =
      ((lowMap h B (v, w, c)).1, (lowMap h B (v, w, c)).2.1,
        Fin.snoc (α := fun _ => ℝ) (lowMap h B (v, w, c)).2.2 a) := by
  have e : Fin.snoc (α := fun _ => ℝ) c a ∘ Fin.castLE h' = c ∘ Fin.castLE h :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) a c (Fin.castLE h i)
  rw [lowMap_apply, lowMap_apply, e]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  dsimp only
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, dite_eq_right (show ¬((Fin.last s : Fin (s + 1)) : ℕ) < t by
      rw [Fin.val_last]; omega), Fin.snoc_last]
  | cast j =>
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]

def liftLow (h : t ≤ s) (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)) :
    ((V × F) × W × (Fin s → ℝ)) →L[ℝ] (V × F) × W × (Fin s → ℝ) :=
  let z : ((V × F) × W × (Fin s → ℝ)) →L[ℝ] V × W × (Fin s → ℝ) :=
    (lowMap h B).comp
      (((ContinuousLinearMap.fst ℝ V F).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ (V × F) _))
  (((ContinuousLinearMap.fst ℝ V _).comp z).prod
    ((ContinuousLinearMap.snd ℝ V F).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((ContinuousLinearMap.snd ℝ V _).comp z)

theorem liftLow_apply (h : t ≤ s) (B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ))
    (a : V) (b : F) (w : W) (c : Fin s → ℝ) :
    liftLow h B ((a, b), w, c) =
      (((lowMap h B (a, w, c)).1, b), (lowMap h B (a, w, c)).2.1, (lowMap h B (a, w, c)).2.2) :=
  rfl

theorem bijective_liftLow [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (h : t ≤ s)
    {B : (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)} (hB : Bijective B) :
    Bijective (liftLow (F := F) h B) := by
  let e : ((V × F) × W × (Fin s → ℝ)) ≃ (V × W × (Fin s → ℝ)) × F :=
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  have h₁ : ⇑(liftLow (F := F) h B) = e.symm ∘ Prod.map (lowMap h B) id ∘ e := rfl
  rw [h₁]
  exact e.symm.bijective.comp (((bijective_lowMap h hB).prodMap bijective_id).comp e.bijective)

theorem continuous_liftLow [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ F] (h : t ≤ s) {Y : Type*} [TopologicalSpace Y]
    {B : Y → (V × W × (Fin t → ℝ)) →L[ℝ] V × W × (Fin t → ℝ)} (hB : Continuous B) :
    Continuous fun y => liftLow (F := F) h (B y) := by
  refine continuous_clm_apply.2 fun ⟨⟨a, b⟩, w, c⟩ => ?_
  have hz : Continuous fun y => lowMap h (B y) (a, w, c) :=
    (continuous_lowMap h hB).clm_apply continuous_const
  exact (hz.fst.prodMk continuous_const).prodMk hz.snd

end LowMap

namespace StableFraming

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s t j N : ℕ}

theorem toFun_congr_point (F : StableFraming I η s) {x y : M} (h : x = y)
    (d : E × (Fin η.amb → ℝ) × (Fin s → ℝ)) : F.toFun x d = F.toFun y d := by
  subst h
  rfl

theorem continuous_toFun_comp (F : StableFraming I η s) {Y : Type*} [TopologicalSpace Y]
    {b : Y → M} (v : Y → TangentBundle I M) (hv : Continuous v) (hb : ∀ y, (v y).proj = b y)
    (w : Y → Fin η.amb → ℝ) (c : Y → Fin s → ℝ) (hw : Continuous w) (hc : Continuous c) :
    Continuous fun y => F.toFun (b y) ((show E from (v y).2), w y, c y) :=
  (F.continuous.comp (hv.prodMk (hw.prodMk hc))).congr fun y => F.toFun_congr_point (hb y) _

theorem toFun_eq_zero_iff (F : StableFraming I η s) (x : M) (u : E) (w : Fin η.amb → ℝ)
    (c : Fin s → ℝ) : F.toFun x (u, w, c) = 0 ↔ u = 0 ∧ η.proj x w = 0 ∧ c = 0 := by
  have hz : F.toFun x (0, 0, 0) = 0 := map_zero (F.toFun x)
  rw [← F.apply_proj x u w c]
  constructor
  · intro h
    have hfix : η.proj x (η.proj x w) = η.proj x w := DFunLike.congr_fun (η.idem x) w
    have h0 : η.proj x 0 = 0 := map_zero _
    have key : ((u, η.proj x w, c) : E × (Fin η.amb → ℝ) × (Fin s → ℝ)) = (0, 0, 0) :=
      (F.bijOn x).injOn hfix h0 (h.trans hz.symm)
    exact ⟨congrArg Prod.fst key, congrArg (fun d => d.2.1) key, congrArg (fun d => d.2.2) key⟩
  · rintro ⟨rfl, h, rfl⟩
    rw [h]
    exact hz

theorem surjective_toFun (F : StableFraming I η s) (x : M) : Surjective (F.toFun x) := fun y => by
  obtain ⟨d, -, h⟩ := (F.bijOn x).surjOn (mem_univ y)
  exact ⟨d, h⟩

def post (F : StableFraming I η s)
    (B : M → (E × (Fin η.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ))
    (hB : Continuous B) (hb : ∀ x, Bijective (B x)) : StableFraming I η s where
  toFun x := (B x).comp (F.toFun x)
  continuous := (hB.comp ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
    continuous_fst)).clm_apply F.continuous
  apply_proj x v w u := congrArg (B x) (F.apply_proj x v w u)
  bijOn x := (hb x).bijOn_univ.comp (F.bijOn x)

theorem homotopic_post (F : StableFraming I η s)
    (B : unitInterval × M →
      (E × (Fin η.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ))
    (hB : Continuous B) (hb : ∀ τ x, Bijective (B (τ, x)))
    (h0 : Continuous fun x => B (0, x)) (h1 : Continuous fun x => B (1, x)) :
    (F.post (fun x => B (0, x)) h0 (hb 0)).Homotopic (F.post (fun x => B (1, x)) h1 (hb 1)) :=
  ⟨fun τ => F.post (fun x => B (τ, x)) (hB.comp (continuous_const.prodMk continuous_id)) (hb τ),
    rfl, rfl, (hB.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
        (continuous_fst.comp continuous_snd)))).clm_apply (F.continuous.comp continuous_snd)⟩

def reindex (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin t → ℝ)) :
    StableFraming I η t where
  toFun x :=
    (((ContinuousLinearEquiv.refl ℝ E).prodCongr
        ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr A)).toContinuousLinearMap.comp
      (F.toFun x)).comp
    ((ContinuousLinearEquiv.refl ℝ (TangentSpace I x)).prodCongr
      ((ContinuousLinearEquiv.refl ℝ (Fin η.amb → ℝ)).prodCongr A.symm)).toContinuousLinearMap
  continuous := by
    have h : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
        F.toFun p.1.proj (p.1.2, p.2.1, A.symm p.2.2) :=
      F.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (A.symm.continuous.comp (continuous_snd.comp continuous_snd))))
    exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
      (A.continuous.comp (continuous_snd.comp (continuous_snd.comp h))))
  apply_proj x v w c := by
    change ((F.toFun x (v, η.proj x w, A.symm c)).1, (F.toFun x (v, η.proj x w, A.symm c)).2.1,
        A (F.toFun x (v, η.proj x w, A.symm c)).2.2) =
      ((F.toFun x (v, w, A.symm c)).1, (F.toFun x (v, w, A.symm c)).2.1,
        A (F.toFun x (v, w, A.symm c)).2.2)
    rw [F.apply_proj]
  bijOn x := by
    let a := (LinearEquiv.refl ℝ (TangentSpace I x)).prodCongr
      ((LinearEquiv.refl ℝ (Fin η.amb → ℝ)).prodCongr A.symm.toLinearEquiv)
    let b := (LinearEquiv.refl ℝ E).prodCongr
      ((LinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr A.toLinearEquiv)
    have ha : BijOn a {p | η.proj x p.2.1 = p.2.1} {p | η.proj x p.2.1 = p.2.1} :=
      ⟨fun p hp => hp, a.injective.injOn, fun p hp => ⟨a.symm p, hp, a.apply_symm_apply p⟩⟩
    exact b.bijective.bijOn_univ.comp ((F.bijOn x).comp ha)

theorem reindex_apply (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin t → ℝ)) (x : M)
    (v : E) (w : Fin η.amb → ℝ) (c : Fin t → ℝ) :
    (F.reindex A).toFun x (v, w, c) =
      ((F.toFun x (v, w, A.symm c)).1, (F.toFun x (v, w, A.symm c)).2.1,
        A (F.toFun x (v, w, A.symm c)).2.2) :=
  rfl

theorem stabilize_append (F : StableFraming I η s) [FiniteDimensional ℝ E] (j : ℕ) (x : M)
    (v : E) (w : Fin η.amb → ℝ) (c : Fin s → ℝ) (d : Fin j → ℝ) :
    (F.stabilize j).toFun x (v, w, appendStab s j (c, d)) =
      ((F.toFun x (v, w, c)).1, (F.toFun x (v, w, c)).2.1,
        appendStab s j ((F.toFun x (v, w, c)).2.2, d)) := by
  have h : (appendStab s j).symm (appendStab s j (c, d)) = (c, d) :=
    (appendStab s j).symm_apply_apply _
  change (splitStab E (Fin η.rank → ℝ) s j).symm
    (F.toFun x (v, w, ((appendStab s j).symm (appendStab s j (c, d))).1),
      ((appendStab s j).symm (appendStab s j (c, d))).2) = _
  rw [h]
  rfl

theorem stablyHomotopic_reindex [FiniteDimensional ℝ E] (F : StableFraming I η s)
    (A : (Fin s → ℝ) ≃L[ℝ] (Fin t → ℝ)) (h : s = t) : F.StablyHomotopic (F.reindex A) := by
  subst h
  exact Tori.stablyHomotopic_conj F A

end StableFraming

theorem exists_frameFactor {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] {Z : Type*} [TopologicalSpace Z]
    {b : Z → M} (hb : Continuous b) {C W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G₀ G₁ : Z → (E × C) →L[ℝ] W)
    (h₀ : Continuous fun p : {p : Z × TangentBundle I M × C // p.2.1.proj = b p.1} =>
      G₀ p.1.1 ((show E from p.1.2.1.2), p.1.2.2))
    (h₁ : Continuous fun p : {p : Z × TangentBundle I M × C // p.2.1.proj = b p.1} =>
      G₁ p.1.1 ((show E from p.1.2.1.2), p.1.2.2))
    (hs : ∀ z, Surjective (G₀ z)) (hk : ∀ z d, G₀ z d = 0 → G₁ z d = 0) :
    ∃ Q : Z → W →L[ℝ] W, Continuous Q ∧ ∀ z d, Q z (G₀ z d) = G₁ z d := by
  have hR : ∀ z, ∃ R : W →L[ℝ] E × C, ∀ y, G₀ z (R y) = y := fun z => by
    obtain ⟨R, hR⟩ := (G₀ z).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (hs z))
    exact ⟨LinearMap.toContinuousLinearMap R, fun y => DFunLike.congr_fun hR y⟩
  choose R hR using hR
  have hQ : ∀ z d, ((G₁ z).comp (R z)) (G₀ z d) = G₁ z d := fun z d => by
    have h := hk z (R z (G₀ z d) - d) (by rw [map_sub, hR, sub_self])
    rw [map_sub, sub_eq_zero] at h
    exact h
  refine ⟨fun z => (G₁ z).comp (R z), continuous_iff_continuousAt.2 fun z₀ => ?_, hQ⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (b z₀) with he
  set O : Set Z := b ⁻¹' e.baseSet with hO
  have hOo : IsOpen O := e.open_baseSet.preimage hb
  have hz₀ : z₀ ∈ O := show b z₀ ∈ e.baseSet from
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (b z₀)
  have hsymm : Continuous fun p : O × E =>
      (⟨b p.1.1, e.symm (b p.1.1) p.2⟩ : TangentBundle I M) :=
    e.continuousOn_symm.comp_continuous
      ((hb.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      fun p => ⟨p.1.2, mem_univ _⟩
  let J : O → (E × C) →L[ℝ] E × C := fun z =>
    (show E →L[ℝ] E from e.symmL ℝ (b z.1)).prodMap (ContinuousLinearMap.id ℝ C)
  have hS : ∀ G : Z → (E × C) →L[ℝ] W,
      (Continuous fun p : {p : Z × TangentBundle I M × C // p.2.1.proj = b p.1} =>
        G p.1.1 ((show E from p.1.2.1.2), p.1.2.2)) → Continuous fun z : O => (G z.1).comp (J z) := by
    intro G hG
    refine continuous_clm_apply.2 fun v => ?_
    have h₂ : Continuous fun z : O =>
        (⟨(z.1, (⟨b z.1, e.symm (b z.1) v.1⟩ : TangentBundle I M), v.2), rfl⟩ :
          {p : Z × TangentBundle I M × C // p.2.1.proj = b p.1}) :=
      (continuous_subtype_val.prodMk
        ((hsymm.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)).subtype_mk _
    refine (hG.comp h₂).congr fun z => ?_
    have h₃ : e.symmL ℝ (b z.1) v.1 = e.symm (b z.1) v.1 := e.symmL_apply z.2 v.1
    exact congrArg (fun a => G z.1 (a, v.2)) h₃.symm
  have hJ : ∀ (z : O) (d : E × C), ∃ d', J z d' = d := fun z d => by
    refine ⟨(e.continuousLinearMapAt ℝ (b z.1) d.1, d.2), ?_⟩
    exact Prod.ext (e.symmL_continuousLinearMapAt z.2 d.1) rfl
  let u : O → W →L[ℝ] W := fun z => ((G₀ z.1).comp (J z)).comp
    ((J ⟨z₀, hz₀⟩).inverse.comp (R z₀))
  have huc : Continuous u := (hS G₀ h₀).clm_comp continuous_const
  let w : O → W →L[ℝ] W := fun z => ((G₁ z.1).comp (J z)).comp
    ((J ⟨z₀, hz₀⟩).inverse.comp (R z₀))
  have hwc : Continuous w := (hS G₁ h₁).clm_comp continuous_const
  have hJ₀ : ∀ d, J ⟨z₀, hz₀⟩ ((J ⟨z₀, hz₀⟩).inverse d) = d := by
    have hbij : Bijective (J ⟨z₀, hz₀⟩) := by
      refine Bijective.prodMap ?_ bijective_id
      exact bijective_iff_has_inverse.2 ⟨e.continuousLinearMapAt ℝ (b z₀),
        fun a => e.continuousLinearMapAt_symmL hz₀ a,
        fun a => e.symmL_continuousLinearMapAt hz₀ a⟩
    let T := (LinearEquiv.ofBijective (J ⟨z₀, hz₀⟩).toLinearMap hbij).toContinuousLinearEquiv
    have hT : J ⟨z₀, hz₀⟩ = (T : (E × C) →L[ℝ] E × C) := rfl
    intro d
    rw [hT, ContinuousLinearMap.inverse_equiv]
    exact T.apply_symm_apply d
  have hu₀ : u ⟨z₀, hz₀⟩ = 1 := ContinuousLinearMap.ext fun y => by
    change G₀ z₀ (J ⟨z₀, hz₀⟩ ((J ⟨z₀, hz₀⟩).inverse (R z₀ y))) = y
    rw [hJ₀, hR]
  have hunit : ∀ᶠ z in 𝓝 (⟨z₀, hz₀⟩ : O), IsUnit (u z) :=
    huc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (hu₀ ▸ isUnit_one))
  have hinv : ContinuousAt (fun z => Ring.inverse (u z)) ⟨z₀, hz₀⟩ := by
    have h := NormedRing.inverse_continuousAt (1 : (W →L[ℝ] W)ˣ)
    rw [Units.val_one, ← hu₀] at h
    exact h.comp huc.continuousAt
  have key : ContinuousAt (fun z : O => (G₁ z.1).comp (R z.1)) ⟨z₀, hz₀⟩ := by
    refine (hwc.continuousAt.clm_comp hinv).congr (hunit.mono fun z hz => ?_)
    refine ContinuousLinearMap.ext fun y => ?_
    set d := J z ((J ⟨z₀, hz₀⟩).inverse (R z₀ (Ring.inverse (u z) y))) with hd
    have h₄ : G₀ z.1 d = y := DFunLike.congr_fun (Ring.mul_inverse_cancel (u z) hz) y
    change G₁ z.1 d = ((G₁ z.1).comp (R z.1)) y
    rw [← h₄, hQ]
  exact hOo.isOpenEmbedding_subtypeVal.continuousAt_iff.1 (show ContinuousAt
    ((fun z => (G₁ z).comp (R z)) ∘ ((↑) : O → Z)) ⟨z₀, hz₀⟩ from key)

end Novikov.WallSurgery.Normal
