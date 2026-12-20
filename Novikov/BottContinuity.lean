module

public import Novikov.Bott

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval
open Matrix Filter Topology

namespace Novikov.Cut

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [ContinuousStar R]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : Type*} [TopologicalSpace Y]

omit [StarRing R] [ContinuousStar R] [Fintype ι] in
theorem continuous_realDiagonal {D : Y → ι → ℝ} (hD : ∀ i, Continuous fun y => D y i) :
    Continuous fun y => realDiagonal (R := R) (D y) :=
  Continuous.matrix_diagonal (continuous_pi fun i =>
    (continuous_algebraMap ℂ R).comp (Complex.continuous_ofReal.comp (hD i)))

omit [StarRing R] [ContinuousStar R] in
theorem continuous_clutchArgument {v : Y → Matrix ι ι R} (hv : Continuous v)
    {D : Y → ι → ℝ} (hD : ∀ i, Continuous fun y => D y i)
    {ξ : Y → ℝ} (hξ : Continuous ξ) :
    Continuous fun y => clutchArgument (v y) (D y) (ξ y) :=
  continuous_const.add (((continuous_loop.comp hξ).sub continuous_const).smul
    ((continuous_realDiagonal hD).mul hv))

omit [StarRing R] [ContinuousStar R] in
theorem continuous_columnProj {a d : Y → Matrix ι ι R} (ha : Continuous a) (hd : Continuous d) :
    Continuous fun y => Column.proj (a y) (d y) := by
  have hr : Continuous fun y => 1-d y*a y := continuous_const.sub (hd.mul ha)
  have hc (s : Fin 3) : Continuous fun y => Column.col (a y) (d y) s := by
    fin_cases s
    · exact hr
    · exact (ha.mul hr).const_smul (1/2:ℝ)
    · exact ha.add ((ha.mul hr).const_smul (1/2:ℝ))
  have hw (s : Fin 3) : Continuous fun y => Column.row (a y) (d y) s := by
    fin_cases s
    · exact hr
    · exact ((hr.mul hd).const_smul (1/2:ℝ)).neg
    · exact hd.add ((hr.mul hd).const_smul (1/2:ℝ))
  exact continuous_matrix fun i k => (hc i).mul (hw k)

theorem continuous_cutProjection (J : Matrix ι ι R)
    {v : Y → Matrix ι ι R} (hv : Continuous v)
    {D : Y → ι → ℝ} (hD : ∀ i, Continuous fun y => D y i)
    {ξ : Y → ℝ} (hξ : Continuous ξ) :
    Continuous fun y => cutProjection J (v y) (D y) (ξ y) := by
  have ha := continuous_clutchArgument hv hD hξ
  exact continuous_columnProj ha ((continuous_const.mul ha.matrix_conjTranspose).mul continuous_const)

theorem continuous_cutStage (J : Matrix ι ι R)
    {v : Y → Matrix ι ι R} (hv : Continuous v)
    {D H : Y → ι → ℝ} (hD : ∀ i, Continuous fun y => D y i) (hH : ∀ i, Continuous fun y => H y i)
    {ξ : Y → ℝ} (hξ : Continuous ξ) :
    Continuous fun y => cutStage J (v y) (D y) (H y) (ξ y) := by
  have hF := continuous_cutProjection J hv hD hξ
  have hC : Continuous fun y => Matrix.diagonal (fun _ : Fin 3 => realDiagonal (R := R) (H y)) :=
    Continuous.matrix_diagonal (continuous_pi fun _ => continuous_realDiagonal hH)
  unfold cutStage
  exact continuous_const.add ((hC.mul (hF.sub continuous_const)).mul hC)

omit [NormedAlgebra ℂ R] [StarRing R] [ContinuousStar R] in
theorem continuous_compMatrix {m n p q : Type*} {a : Y → Matrix m n (Matrix p q R)}
    (ha : Continuous a) : Continuous fun y => Matrix.comp m n p q R (a y) :=
  continuous_matrix fun i j => (ha.matrix_elem i.1 j.1).matrix_elem i.2 j.2

theorem gap_le_one {G : Type*} (z : EFin G) (j : ℕ) : gap z j ≤ 1 := by
  rw [gap_eq_rankGap,Layers.rankGap_eq_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun D hD _ => mul_nonneg (Nat.cast_nonneg _) ((Layers.probabilityLayers z).nn D))).trans_eq
      (Layers.probabilityLayers_mass z)

omit [ContinuousStar R] in
theorem cutStage_zeroEta (J v : Matrix ι ι R) (D : ι → ℝ) (ξ : ℝ) :
    cutStage J v D (fun _ => 0) ξ = Column.third (Matrix ι ι R) := by
  have hD : realDiagonal (R := R) (fun _ : ι => 0) = 0 := by ext; simp [realDiagonal]
  simp [cutStage,hD]

variable {G : Type*} [Group G]

def sphereCutStage (J v : Matrix ι ι R) (z : ι → EFin G) (j m : ℕ) (shift : I)
    (x : Sphere) : Matrix (Fin 3) (Fin 3) (Matrix ι ι R) :=
  x.elim (Column.third (Matrix ι ι R)) fun p =>
    cutStage J v (fun i => chi (delta m) (p.2-(shift:ℝ)*gap (z i) j))
      (fun i => eta (delta m) (p.2-(shift:ℝ)*gap (z i) j)) p.1

omit [Group G] in
omit [ContinuousStar R] in
theorem sphereCutStage_outside (J v : Matrix ι ι R) (hJJ : J*J=1)
    (z : ι → EFin G) (j : ℕ) {m : ℕ} (hm : 0 < m) (shift : I) (p : ℝ×ℝ)
    (hp : p ∉ Set.Icc (-1) 1 ×ˢ Set.Icc (-3*delta m) (1+3*delta m)) :
    sphereCutStage J v z j m shift p = Column.third (Matrix ι ι R) := by
  have hδ : 0 < delta m := by unfold delta; positivity
  by_cases hx : |p.1| ≤ 1
  · have ht : p.2 < -3*delta m ∨ 1+3*delta m < p.2 := by
      by_contra! h
      exact hp ⟨abs_le.mp hx,⟨h.1,h.2⟩⟩
    have hη (i : ι) : eta (delta m) (p.2-(shift:ℝ)*gap (z i) j)=0 := by
      apply eta_of_ge hδ
      have h₁ : 0 ≤ (shift:ℝ)*gap (z i) j := mul_nonneg shift.2.1 (gap_nonneg _ _)
      have h₂ : (shift:ℝ)*gap (z i) j ≤ 1 :=
        (mul_le_of_le_one_left (gap_nonneg _ _) shift.2.2).trans (gap_le_one _ _)
      rcases ht with ht|ht
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    change cutStage J v _ _ _ = _
    rw [show (fun i : ι => eta (delta m) (p.2-(shift:ℝ)*gap (z i) j)) = fun _ => 0 from funext hη]
    exact cutStage_zeroEta J v _ _
  · have hloop : loop p.1=1 := (le_abs.mp (le_of_not_ge hx)).elim loop_of_ge (fun h => loop_of_le (by linarith))
    exact cutStage_scalar_loop J v _ _ _ hJJ hloop

omit [Group G] in
theorem sphereCutStage_continuous (J : Matrix ι ι R) (hJJ : J*J=1) (z : ι → EFin G)
    (j : ℕ) {m : ℕ} (hm : 0 < m) :
    Continuous fun x : (Matrix ι ι R × I) × Sphere => sphereCutStage J x.1.1 z j m x.1.2 x.2 := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨v,s⟩,p⟩
  cases p using OnePoint.rec with
  | infty =>
    let K : Set (ℝ×ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-3*delta m) (1+3*delta m)
    let L : Set Sphere := ((↑) '' K)ᶜ
    have hLc : IsOpen L :=
      ((isCompact_Icc.prod isCompact_Icc).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hL : (OnePoint.infty : Sphere) ∈ L := by simp [L]
    have hnear : {x : (Matrix ι ι R × I) × Sphere | x.2 ∈ L} ∈ 𝓝 ((v,s),OnePoint.infty) :=
      (hLc.preimage continuous_snd).mem_nhds hL
    have heq :
        (fun x : (Matrix ι ι R × I) × Sphere => sphereCutStage J x.1.1 z j m x.1.2 x.2)
        =ᶠ[𝓝 ((v,s),OnePoint.infty)] (fun _ => Column.third (Matrix ι ι R)) := by
      apply Filter.mem_of_superset hnear
      rintro ⟨⟨a,b⟩,x⟩ hx
      cases x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        exact sphereCutStage_outside J a hJJ z j hm b p (fun h => hx ⟨p,h,rfl⟩)
    exact (continuousAt_congr heq).2 continuousAt_const
  | coe p =>
    let e := Prod.map (id : Matrix ι ι R × I → Matrix ι ι R × I) ((↑) : ℝ×ℝ → Sphere)
    have he : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    apply (he.continuousAt_iff (x := ((v,s),p))).mp
    show ContinuousAt (fun x : (Matrix ι ι R × I) × (ℝ×ℝ) =>
      cutStage J x.1.1 (fun i => chi (delta m) (x.2.2-(x.1.2:ℝ)*gap (z i) j))
        (fun i => eta (delta m) (x.2.2-(x.1.2:ℝ)*gap (z i) j)) x.2.1) ((v,s),p)
    exact (continuous_cutStage J continuous_fst.fst
      (fun i => continuous_chi.comp (continuous_snd.snd.sub (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst) |>.mul_const _)))
      (fun i => continuous_eta.comp (continuous_snd.snd.sub (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst) |>.mul_const _))) continuous_snd.fst).continuousAt


def sphereTower (J v : Matrix ι ι R) (z : ι → EFin G) (m : ℕ) (shift : I) :
    (n : ℕ) → (Fin n → Sphere) → Matrix (IndexCopies ι n) (IndexCopies ι n) R
  | 0, _ => v
  | n+1, x => Matrix.comp _ _ _ _ _
      (sphereCutStage (blockPairing J n) (sphereTower J v z m shift n (fun k => x k.castSucc))
        (fun i => z (original n i)) (n+1) m shift (x (Fin.last n)))

omit [Group G] in
theorem continuous_sphereTower [StarModule ℂ R] (J v : Matrix ι ι R) (hJJ : J*J=1) (z : ι → EFin G)
    {m : ℕ} (hm : 0 < m) :
    ∀ n, Continuous fun x : I × (Fin n → Sphere) => sphereTower J v z m x.1 n x.2 := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hprev : Continuous fun x : I × (Fin (n+1) → Sphere) =>
        sphereTower J v z m x.1 n (fun k => x.2 k.castSucc) :=
      ih.comp (continuous_fst.prodMk (continuous_pi fun k => (continuous_apply k.castSucc).comp continuous_snd))
    have hpoint : Continuous fun x : I × (Fin (n+1) → Sphere) => x.2 (Fin.last n) :=
      (continuous_apply (Fin.last n)).comp continuous_snd
    exact continuous_compMatrix ((sphereCutStage_continuous (blockPairing J n) (blockPairing_sq hJJ n)
      (fun i => z (original n i)) (n+1) hm).comp ((hprev.prodMk continuous_fst).prodMk hpoint))

omit [Group G] in
theorem continuous_sphereTower_full [StarModule ℂ R] (J : Matrix ι ι R)
    (hJJ : J*J=1) (z : ι→EFin G) {m : ℕ} (hm : 0 < m) :
    ∀ n, Continuous fun x : (Matrix ι ι R × I) × (Fin n→Sphere) =>
      sphereTower J x.1.1 z m x.1.2 n x.2 := by
  intro n
  induction n with
  | zero => exact continuous_fst.fst
  | succ n ih =>
    have hprev : Continuous fun x : (Matrix ι ι R × I) × (Fin (n+1)→Sphere) =>
        sphereTower J x.1.1 z m x.1.2 n (fun k=>x.2 k.castSucc) :=
      ih.comp (continuous_fst.prodMk (continuous_pi fun k=>(continuous_apply k.castSucc).comp continuous_snd))
    have hpoint : Continuous fun x : (Matrix ι ι R × I) × (Fin (n+1)→Sphere) => x.2 (Fin.last n) :=
      (continuous_apply (Fin.last n)).comp continuous_snd
    exact continuous_compMatrix ((sphereCutStage_continuous (blockPairing J n) (blockPairing_sq hJJ n)
      (fun i=>z (original n i)) (n+1) hm).comp ((hprev.prodMk continuous_fst.snd).prodMk hpoint))

omit [ContinuousStar R] [Group G] in
theorem sphereTower_finite (J v : Matrix ι ι R) (z : ι → EFin G) (m : ℕ)
    (shift : I) (ξ t : ℕ → ℝ) :
    ∀ n, sphereTower J v z m shift n (fun k => (((ξ (k.val+1),t (k.val+1)) : ℝ×ℝ) : Sphere)) =
      cutTower v J z m ξ t shift n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sphereTower,cutTower]
    have he : (fun k : Fin n => ((↑(ξ (k.castSucc.val+1),t (k.castSucc.val+1))) : Sphere)) =
        (fun k : Fin n => ((↑(ξ (k.val+1),t (k.val+1))) : Sphere)) := rfl
    rw [he,ih]
    rfl

section Geometry

variable [StarModule ℂ R]

omit [ContinuousStar R] [Group G] in
theorem sphereTower_orthogonal {J v : Matrix ι ι R} (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hv : vᴴ*J=J*v) (z : ι → EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k = 0)
    (m : ℕ) (shift : I) :
    ∀ n (x : Fin n → Sphere), (sphereTower J v z m shift n x)ᴴ * blockPairing J n =
      blockPairing J n * sphereTower J v z m shift n x := by
  intro n x
  cases n with
  | zero => exact hv
  | succ n =>
    let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R
    let Jn := blockPairing J n
    let vn := sphereTower J v z m shift n (fun k => x k.castSucc)
    let F := sphereCutStage Jn vn (fun i => z (original n i)) (n+1) m shift (x (Fin.last n))
    have hF : Fᴴ * signedPairing Jn = signedPairing Jn * F := by
      unfold F
      cases x (Fin.last n) using OnePoint.rec with
      | infty => exact third_orthogonal Jn
      | coe p =>
        let H := fun i : IndexCopies ι n => eta (delta m) (p.2-(shift:ℝ)*gap (z (original n i)) (n+1))
        let D := fun i : IndexCopies ι n => chi (delta m) (p.2-(shift:ℝ)*gap (z (original n i)) (n+1))
        have hH : Commute (realDiagonal (R := R) H) Jn :=
          realDiagonal_commutes (fun i => z (original n i)) (blockPairing_respects z hJpos n)
            (fun w => eta (delta m) (p.2-(shift:ℝ)*gap w (n+1)))
        exact cutStage_orthogonal Jn vn (blockPairing_star hJ n) (blockPairing_sq hJJ n) D H hH p.1
    change f Fᴴ * f (signedPairing Jn) = f (signedPairing Jn) * f F
    rw [← map_mul,← map_mul,hF]

end Geometry

section Crossed

open Bost WithLp

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {z : ι → EFin G}

local notation "B" => CutAlgebra α

theorem sphereTower_propagates {J v : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (hJ : Propagates z 0 J) (hv : Propagates z r v) (m : ℕ) (shift : I) :
    ∀ n (x : Fin n → Sphere),
      Propagates (fun i => z (original n i)) (6^n*r) (sphereTower J v z m shift n x) := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero,one_mul]
    exact hv
  | succ n ih =>
    intro x
    rw [sphereTower,pow_succ,mul_comm _ (6:ℝ),mul_assoc]
    cases x (Fin.last n) using OnePoint.rec with
    | infty =>
      rintro ⟨s,i⟩ ⟨q,k⟩
      exact (propagates_mono (by positivity) (propagates_third (α := α)
        (z := fun i => z (original n i)) s q)) i k
    | coe p =>
      exact propagates_cutStage (mul_nonneg (by positivity) hr) (ih _) (blockPairing_propagates hJ n) _ _ _

theorem sphereTower_infinity_isolated {J v : Matrix ι ι B} (hJ : Isolated z Set.univ J)
    (m : ℕ) (shift : I) :
    ∀ n (x : Fin n → Sphere), (∃ k, x k = OnePoint.infty) →
      Isolated (fun i => z (original n i)) Set.univ (sphereTower J v z m shift n x) := by
  intro n
  induction n with
  | zero =>
    intro x ⟨k,hk⟩
    exact k.elim0
  | succ n ih =>
    intro x ⟨k,hk⟩
    rw [sphereTower]
    by_cases hlast : x (Fin.last n) = OnePoint.infty
    · rw [hlast]
      rintro ⟨s,i⟩ ⟨q,l⟩ h
      exact isolated_third (α := α) (orig := fun i => z (original n i)) (E := Set.univ) s q i l h
    · have hprev : ∃ k' : Fin n, x k'.castSucc = OnePoint.infty := by
        refine Fin.lastCases ?_ ?_ k hk
        · intro h
          exact (hlast h).elim
        · intro k' h
          exact ⟨k',h⟩
      have hv := ih _ hprev
      have hJn := blockPairing_isolated hJ n
      cases hh : x (Fin.last n) using OnePoint.rec with
      | infty => exact (hlast hh).elim
      | coe p => exact isolated_cutStage hJn hv _ _ _

open scoped Matrix.Norms.Operator

def correctedSphereTower (J v : Matrix ι ι B) (z : ι → EFin G) (m : ℕ) (shift : I)
    (x : Fin m → Sphere) : Matrix (IndexCopies ι m) (IndexCopies ι m) B :=
  idemFix (sphereTower J v z m shift m x)

theorem correctedSphereTower_infty_scalar {J v : Matrix ι ι B} (hJ : Isolated z Set.univ J)
    (m : ℕ) (shift : I) (x : Fin m → Sphere) (hx : ∃ k, x k = OnePoint.infty) :
    ∀ i k, (ofLp (correctedSphereTower J v z m shift x i k)).snd = 0 := by
  let S := isolatedSubring (α := α) (fun i => z (original m i)) Set.univ
  have hS : IsClosed S.carrier := isolatedSubring_closed _ _
  have hM : sphereTower J v z m shift m x ∈ S := sphereTower_infinity_isolated hJ m shift m x hx
  have hc : correctedSphereTower J v z m shift x ∈ S := idemFix_mem hS hM
  intro i k
  exact (hc i k (Or.inl (Set.mem_univ _))).1

theorem correctedSphereTower_finite {J v : Matrix ι ι B} (m : ℕ)
    (shift : I) (ξ t : ℕ → ℝ) :
    correctedSphereTower J v z m shift (fun k => (((ξ (k.val+1),t (k.val+1)) : ℝ×ℝ) : Sphere)) =
      correctedCut v J z m ξ t shift := by
  unfold correctedSphereTower correctedCut
  rw [sphereTower_finite]

end Crossed

end Novikov.Cut
