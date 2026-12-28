module

public import Solution.Shared

@[expose] public section

namespace Arxiv.«0805.3777»

section Helpers

/-! ## Part 1: 3-Tensor Indexing, Mode-3 Flattening, and Lower Bound on Dense Open Set -/

private def mkIdx3 {m₁ m₂ m₃ : ℕ} (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    HolorIndex [m₁, m₂, m₃] :=
  ⟨[i.val, j.val, k.val], by simp [i.isLt, j.isLt, k.isLt]⟩

private def idx3Equiv (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃) ≃ HolorIndex [m₁, m₂, m₃] where
  toFun p := mkIdx3 p.1 p.2.1 p.2.2
  invFun idx :=
    match idx with
    | ⟨[i, j, k], hlt⟩ =>
      have h1 : i < m₁ := (List.forall₂_cons.mp hlt).1
      have h2 : j < m₂ := (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).1
      have h3 : k < m₃ :=
        (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).2).1
      (⟨i, h1⟩, ⟨j, h2⟩, ⟨k, h3⟩)
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    rfl
  right_inv := by
    rintro ⟨l, hl⟩
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | _⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · rfl
    · simp at hl

private def holor3Homeomorph (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃ → ℂ) ≃ₜ Holor ℂ [m₁, m₂, m₃] where
  toFun y idx := y ((idx3Equiv m₁ m₂ m₃).symm idx)
  invFun T p := T (idx3Equiv m₁ m₂ m₃ p)
  left_inv y := funext fun p => by simp
  right_inv T := funext fun idx => by simp
  continuous_toFun := continuous_pi fun idx => continuous_apply ((idx3Equiv m₁ m₂ m₃).symm idx)
  continuous_invFun := continuous_pi fun p => continuous_apply (idx3Equiv m₁ m₂ m₃ p)

/-- Slicing in the first two modes gives at most `m₁ * m₂` rank-one summands. -/
private lemma cprank_le_mul_first_two {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    T.cprank ≤ m₁ * m₂ := by
  let term : Fin m₁ × Fin m₂ → Holor ℂ [m₁, m₂, m₃] := fun ⟨i₀, j₀⟩ =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], _⟩ => if i = i₀.val then 1 else 0
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], _⟩ => if j = j₀.val then 1 else 0
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => T (mkIdx3 i₀ j₀ ⟨k, (List.forall₂_cons.mp hk).1⟩)
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ p : Fin m₁ × Fin m₂, Holor.CPRankMax1 (term p) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : T = ∑ p : Fin m₁ × Fin m₂, term p := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ p : Fin m₁ × Fin m₂, term p) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ p : Fin m₁ × Fin m₂, term p (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl,
      Finset.sum_eq_single (i, j)]
    · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    · rintro ⟨i', j'⟩ _ hne
      have : i.val ≠ i'.val ∨ j.val ≠ j'.val := by
        by_contra hall
        push Not at hall
        exact hne (Prod.ext (Fin.ext hall.1.symm) (Fin.ext hall.2.symm))
      rcases this with hi | hj
      · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop, hi]
      · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmax : ∀ S : Finset (Fin m₁ × Fin m₂), Holor.CPRankMax S.card (∑ p ∈ S, term p) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert p S hp ih =>
      rw [Finset.card_insert_of_notMem hp, Finset.sum_insert hp]
      exact Holor.CPRankMax.succ S.card (term p) (∑ x ∈ S, term x) (hterm_r1 p) ih
  have hspec : Holor.CPRankMax (m₁ * m₂) T := by
    rw [hsum]
    simpa [Fintype.card_prod, Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec

/-- Mode-3 flattening of a 3-tensor: an `(m₁ * m₂) × m₃` matrix. -/
private def flatten3 {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₃) ℂ :=
  fun p k => T (mkIdx3 p.1 p.2 k)

private lemma flatten3_zero (m₁ m₂ m₃ : ℕ) :
    flatten3 (0 : Holor ℂ [m₁, m₂, m₃]) = 0 := rfl

private lemma flatten3_add {m₁ m₂ m₃ : ℕ} (T₁ T₂ : Holor ℂ [m₁, m₂, m₃]) :
    flatten3 (T₁ + T₂) = flatten3 T₁ + flatten3 T₂ := rfl

private lemma rank_vecMulVec_le_one {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℂ) (v : β → ℂ) : (Matrix.vecMulVec u v).rank ≤ 1 := by
  have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨w, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVec w = (dotProduct v w) • u := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [Matrix.mulVecLin_apply, hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  calc (Matrix.vecMulVec u v).rank
      = Module.finrank ℂ (LinearMap.range (Matrix.vecMulVec u v).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ {u}) := Submodule.finrank_mono hle
    _ ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({u} : Set (α → ℂ))

private lemma flatten3_cprankMax1_rank_le_one {m₁ m₂ m₃ : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax1 T) : (flatten3 T).rank ≤ 1 := by
  cases h with
  | cons a b hb =>
    cases hb with
    | cons b₁ b₂ hb₂ =>
      cases hb₂ with
      | cons c₁ c₂ hc₂ =>
        cases hc₂ with
        | nil =>
          have hflat : flatten3 (Holor.mul a (Holor.mul b₁ (Holor.mul c₁ c₂))) =
              Matrix.vecMulVec
                (fun p : Fin m₁ × Fin m₂ =>
                  a ⟨[p.1.val], by simp [p.1.isLt]⟩ * b₁ ⟨[p.2.val], by simp [p.2.isLt]⟩)
                (fun k : Fin m₃ =>
                  c₁ ⟨[k.val], by simp [k.isLt]⟩ * c₂ ⟨[], by simp⟩) := by
            ext ⟨i, j⟩ k
            simp [flatten3, mkIdx3, Matrix.vecMulVec, Holor.mul, HolorIndex.take, HolorIndex.drop]
            ring
          rw [hflat]
          exact rank_vecMulVec_le_one _ _

private lemma matrix_rank_add_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  let SA : Submodule ℂ (α → ℂ) := LinearMap.range A.mulVecLin
  let SB : Submodule ℂ (α → ℂ) := LinearMap.range B.mulVecLin
  have hle : LinearMap.range (A + B).mulVecLin ≤ SA ⊔ SB := by
    rintro _ ⟨w, rfl⟩
    have hadd : (A + B).mulVecLin w = A.mulVecLin w + B.mulVecLin w := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  calc (A + B).rank
      = Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (SA ⊔ SB : Submodule ℂ (α → ℂ)) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ SA + Module.finrank ℂ SB := by omega
    _ = A.rank + B.rank := rfl

private lemma rank_flatten3_le_of_cprankMax {m₁ m₂ m₃ r : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax r T) : (flatten3 T).rank ≤ r := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      rw [flatten3_zero]
      simp [Matrix.rank]
  | succ r ih =>
    cases h with
    | succ =>
      rename_i x y h1 hrest
      rw [flatten3_add]
      calc (flatten3 x + flatten3 y).rank
          ≤ (flatten3 x).rank + (flatten3 y).rank := matrix_rank_add_le _ _
        _ ≤ 1 + r := Nat.add_le_add (flatten3_cprankMax1_rank_le_one h1) (ih hrest)
        _ = r + 1 := Nat.add_comm _ _

private lemma rank_flatten3_le_cprank {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    (flatten3 T).rank ≤ T.cprank := by
  classical
  have hspec : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n T)
      ⟨[m₁, m₂, m₃].prod, Holor.cprankMax_upper_bound T⟩
  exact rank_flatten3_le_of_cprankMax hspec

private lemma rank_submatrix_le {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (M : Matrix α β ℂ) (e₁ : α' → α) (e₂ : β' ↪ β) :
    (M.submatrix e₁ e₂).rank ≤ M.rank := by
  classical
  let proj : (α → ℂ) →ₗ[ℂ] (α' → ℂ) :=
    { toFun := fun v i => v (e₁ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ext0 : (β' → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun w j => ∑ b : β', if e₂ b = j then w b else 0
      map_add' := fun u v => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      map_smul' := fun c u => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp }
  have hcomp : (M.submatrix e₁ e₂).mulVecLin = proj.comp (M.mulVecLin.comp ext0) := by
    apply LinearMap.ext
    intro w
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, proj, ext0, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ j : β', M (e₁ i) (e₂ j) * w j
        = ∑ b : β', ∑ j : β, if e₂ b = j then M (e₁ i) j * w b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ j : β, ∑ b : β', if e₂ b = j then M (e₁ i) j * w b else 0 := Finset.sum_comm
      _ = ∑ j : β, M (e₁ i) j * ∑ b : β', if e₂ b = j then w b else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hrange : LinearMap.range (M.submatrix e₁ e₂).mulVecLin ≤
      Submodule.map proj (LinearMap.range M.mulVecLin) := by
    rw [hcomp]
    rintro _ ⟨w, rfl⟩
    exact ⟨M.mulVecLin (ext0 w), ⟨ext0 w, rfl⟩, rfl⟩
  calc (M.submatrix e₁ e₂).rank
      = Module.finrank ℂ (LinearMap.range (M.submatrix e₁ e₂).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.map proj (LinearMap.range M.mulVecLin)) :=
        Submodule.finrank_mono hrange
    _ ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
        Submodule.finrank_map_le proj (LinearMap.range M.mulVecLin)
    _ = M.rank := rfl

private lemma dense_open_cprank_ge_min (m₁ m₂ m₃ : ℕ) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧
      ∀ T ∈ U, min m₃ (m₁ * m₂) ≤ T.cprank := by
  classical
  set r := min m₃ (m₁ * m₂)
  have hr1 : r ≤ m₁ * m₂ := Nat.min_le_right _ _
  have hr2 : r ≤ m₃ := Nat.min_le_left _ _
  let e1 : Fin r ↪ Fin m₁ × Fin m₂ :=
    (Fin.castLEEmb hr1).trans
      ((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m₁ × Fin m₂) = m₁ * m₂)).symm.toEmbedding)
  let e2 : Fin r ↪ Fin m₃ := Fin.castLEEmb hr2
  let subMat : Holor ℂ [m₁, m₂, m₃] → Matrix (Fin r) (Fin r) ℂ :=
    fun T => (flatten3 T).submatrix e1 e2
  let U : Set (Holor ℂ [m₁, m₂, m₃]) := {T | (subMat T).det ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun T : Holor ℂ [m₁, m₂, m₃] => (subMat T).det) := by
      apply Continuous.matrix_det
      exact continuous_pi fun a => continuous_pi fun b =>
        continuous_apply (mkIdx3 (e1 a).1 (e1 a).2 (e2 b))
    exact isOpen_ne.preimage hcont
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro T
    let I₀ : Holor ℂ [m₁, m₂, m₃] := fun idx =>
      if ∃ a : Fin r, idx = mkIdx3 (e1 a).1 (e1 a).2 (e2 a) then 1 else 0
    have hsub_I₀ : subMat I₀ = (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext a b
      simp only [subMat, Matrix.submatrix_apply, flatten3, I₀, Matrix.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨a', ha'⟩ := h1
        have htuple : ((e1 a).1, (e1 a).2, e2 b) = ((e1 a').1, (e1 a').2, e2 a') :=
          (idx3Equiv m₁ m₂ m₃).injective ha'
        have he1 : e1 a = e1 a' :=
          Prod.ext (congrArg (fun p => p.1) htuple) (congrArg (fun p => p.2.1) htuple)
        have he2 : e2 b = e2 a' := congrArg (fun p => p.2.2) htuple
        exact absurd ((e1.injective he1).trans (e2.injective he2).symm) h2
      · exfalso; exact h1 ⟨b, by rw [h2]⟩
      · rfl
    have hsub_add : ∀ c : ℂ, subMat (T + c • I₀) = subMat T + c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      intro c
      rw [← hsub_I₀]
      rfl
    have hpoly : ∀ c : ℂ, (subMat (T + c • I₀)).det = (-subMat T).charpoly.eval c := by
      intro c
      rw [hsub_add c, Matrix.eval_charpoly]
      congr 1
      ext a b
      simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      ring
    have hmonic : (-subMat T).charpoly.Monic := Matrix.charpoly_monic _
    have hne0 : (-subMat T).charpoly ≠ 0 := hmonic.ne_zero
    have hev : ∀ᶠ N : ℕ in Filter.atTop, T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀ ∈ U := by
      have hinj : Function.Injective (fun N : ℕ => (((N : ℝ) + 1)⁻¹ : ℂ)) := by
        intro a b hab
        have h1 : ((a : ℝ) + 1)⁻¹ = ((b : ℝ) + 1)⁻¹ := Complex.ofReal_injective (by simpa using hab)
        have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective h1
        exact_mod_cast (by linarith : (a : ℝ) = b)
      have hfinN : {N : ℕ | (-subMat T).charpoly.eval (((N : ℝ) + 1)⁻¹ : ℂ) = 0}.Finite := by
        refine Set.Finite.preimage hinj.injOn (s := {c : ℂ | (-subMat T).charpoly.eval c = 0}) ?_
        refine ((-subMat T).charpoly.roots.toFinset.finite_toSet).subset ?_
        intro c hc
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
        exact hc
      obtain ⟨M, hM⟩ := hfinN.bddAbove
      rw [Filter.eventually_atTop]
      refine ⟨M + 1, fun N hN => ?_⟩
      show (subMat (T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀)).det ≠ 0
      rw [hpoly]
      intro hroot
      have hle : N ≤ M := hM hroot
      omega
    have htend : Filter.Tendsto (fun N : ℕ => T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀)
        Filter.atTop (nhds T) := by
      refine tendsto_pi_nhds.mpr fun idx => ?_
      have h0 : Filter.Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
        have hr : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc : Filter.Tendsto (fun N : ℕ => Complex.ofReal (((N : ℝ) + 1)⁻¹))
            Filter.atTop (nhds (Complex.ofReal 0)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using hc
      change Filter.Tendsto (fun N : ℕ => T idx + (((N : ℝ) + 1)⁻¹ : ℂ) * I₀ idx)
        Filter.atTop (nhds (T idx))
      simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend hev
  · intro T hT
    have hdet : (subMat T).det ≠ 0 := hT
    have hrank_sub : (subMat T).rank = r := by
      rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet))]
      simp
    have hle : (subMat T).rank ≤ (flatten3 T).rank := rank_submatrix_le (flatten3 T) e1 e2
    exact hrank_sub ▸ hle.trans (rank_flatten3_le_cprank T)

/-! ## Part 2: Dominant Polynomial Map Engine (Chevalley + Nullstellensatz + IFT) -/

private lemma eval₂_optionEquivLeft {σ : Type*}
    (z : ℂ) (w : σ → ℂ) (q : MvPolynomial (Option σ) ℂ) :
    Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom z (MvPolynomial.optionEquivLeft ℂ σ q) =
      MvPolynomial.aeval (Option.elim' z w) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.optionEquivLeft_C]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval₂_add, map_add, h₁, h₂]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp, MvPolynomial.aeval_X]
    cases o with
    | none => simp [MvPolynomial.optionEquivLeft_X_none]
    | some s => simp [MvPolynomial.optionEquivLeft_X_some]

/-- A multivariate polynomial over `ℂ` vanishing on a nonempty open set is identically zero. -/
private lemma mvPolynomial_eq_zero_of_eq_zero_on_open
    {τ : Type} [Fintype τ] [DecidableEq τ]
    (q : MvPolynomial τ ℂ) {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hq : ∀ y ∈ V, MvPolynomial.aeval y q = 0) : q = 0 := by
  induction hn : Fintype.card τ generalizing τ with
  | zero =>
    have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨y, hyV⟩ := hVne
    have h0 := hq y hyV
    rw [MvPolynomial.eq_C_of_isEmpty q] at h0 ⊢
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [h0, map_zero]
  | succ n ih =>
    obtain ⟨y₀, hy₀⟩ := hVne
    have hnonempty : Nonempty τ := Fintype.card_pos_iff.mp (by omega)
    let t₀ : τ := Classical.arbitrary τ
    let e : Option {t : τ // t ≠ t₀} ≃ τ := Equiv.optionSubtypeNe t₀
    let q' : MvPolynomial (Option {t : τ // t ≠ t₀}) ℂ := MvPolynomial.rename e.symm q
    suffices hq' : q' = 0 by
      have h1 : MvPolynomial.rename e q' = 0 := by rw [hq', map_zero]
      have h2 : MvPolynomial.rename e q' = q := by
        have hcomp : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
        simp only [q', MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
        rfl
      exact h2 ▸ h1
    let p : Polynomial (MvPolynomial {t : τ // t ≠ t₀} ℂ) :=
      MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀} q'
    suffices hp : p = 0 by
      exact (MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀}).injective (by simpa [p] using hp)
    let φ : ℂ × ({t : τ // t ≠ t₀} → ℂ) → (τ → ℂ) :=
      fun ⟨z, w⟩ t => if h : t = t₀ then z else w ⟨t, h⟩
    have hφ_cont : Continuous φ := by
      apply continuous_pi
      intro t
      by_cases h : t = t₀
      · simp [φ, h]; exact continuous_fst
      · simp [φ, h]; exact (continuous_apply (⟨t, h⟩ : {t : τ // t ≠ t₀})).comp continuous_snd
    have hφ_y₀ : φ (y₀ t₀, fun t => y₀ t.1) = y₀ := by
      ext t; by_cases h : t = t₀ <;> simp [φ, h]
    have hmem : (y₀ t₀, fun t : {t : τ // t ≠ t₀} => y₀ t.1) ∈ φ ⁻¹' V := by
      simpa [hφ_y₀] using hy₀
    have hopen' : IsOpen (φ ⁻¹' V) := hVopen.preimage hφ_cont
    rw [isOpen_prod_iff] at hopen'
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₀, hw₀, hprod⟩ := hopen' _ _ hmem
    have hcard : Fintype.card {t : τ // t ≠ t₀} = n := by
      have h := Fintype.card_congr e
      rw [Fintype.card_option, hn] at h
      omega
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    simp only [Polynomial.coeff_zero]
    refine ih (p.coeff k) hU₂ ⟨fun t => y₀ t.1, hw₀⟩ (fun w hw => ?_) hcard
    let r : Polynomial ℂ := p.map (MvPolynomial.aeval w).toRingHom
    have hr_zero_on_U₁ : ∀ z ∈ U₁, r.eval z = 0 := by
      intro z hz
      have hmemV : φ (z, w) ∈ V := hprod (Set.mk_mem_prod hz hw)
      have hqv : MvPolynomial.aeval (φ (z, w)) q = 0 := hq _ hmemV
      have hev : r.eval z = MvPolynomial.aeval (φ (z, w)) q := by
        simp only [r, p, Polynomial.eval_map]
        rw [eval₂_optionEquivLeft z w q', MvPolynomial.aeval_rename]
        congr 1
        ext t
        rcases eq_or_ne t t₀ with rfl | hne
        · have hnone : e.symm t₀ = none := e.symm_apply_eq.mpr rfl
          simp [φ, hnone]
        · have hsome : e.symm t = some ⟨t, hne⟩ := e.symm_apply_eq.mpr rfl
          simp [φ, hne, hsome]
      rw [hev, hqv]
    have hU₁_inf : U₁.Infinite := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁ (y₀ t₀) hz₀
      have hinf : (Metric.ball (y₀ t₀) ε).Infinite := by
        have hsub : (fun m : ℕ => y₀ t₀ + ((ε / (m + 2 : ℝ)) : ℂ)) '' Set.univ ⊆
            Metric.ball (y₀ t₀) ε := by
          rintro _ ⟨m, -, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hcast : ((ε / (m + 2 : ℝ)) : ℂ) = Complex.ofReal (ε / ((m : ℝ) + 2)) := by
            push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hε (by linarith)
        refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
        intro a _ b _ hab
        have h1 : ((ε / (a + 2 : ℝ)) : ℂ) = ((ε / (b + 2 : ℝ)) : ℂ) := add_left_cancel hab
        have h2 : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) :=
          Complex.ofReal_injective (by simpa using h1)
        have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff (by positivity) (by positivity)).mp h2
          nlinarith
        exact_mod_cast (by linarith : (a : ℝ) = b)
      exact hinf.mono hball
    have hr0 : r = 0 := by
      by_contra hne
      have hsub : U₁ ⊆ (r.roots.toFinset : Set ℂ) := fun z hz => by
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hr_zero_on_U₁ z hz]
      exact hU₁_inf ((r.roots.toFinset.finite_toSet).subset hsub)
    have hcoeff : r.coeff k = 0 := by rw [hr0, Polynomial.coeff_zero]
    simpa [r, Polynomial.coeff_map] using hcoeff

private lemma continuous_mvPolynomial_aeval {τ : Type} [Fintype τ] (g : MvPolynomial τ ℂ) :
    Continuous (fun y : τ → ℂ => MvPolynomial.aeval y g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p t hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply t)

/-- The nonvanishing locus of a nonzero multivariate polynomial over `ℂ` is open and dense. -/
private lemma dense_open_nonvanishing_mvPolynomial
    {τ : Type} [Fintype τ] [DecidableEq τ]
    {g : MvPolynomial τ ℂ} (hg : g ≠ 0) :
    IsOpen {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} ∧
    Dense {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} := by
  refine ⟨isOpen_ne.preimage (continuous_mvPolynomial_aeval g), ?_⟩
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  by_contra hdisj
  have hzero : ∀ y ∈ V, MvPolynomial.aeval y g = 0 := by
    intro y hy
    by_contra hne
    exact hdisj ⟨y, hy, hne⟩
  exact hg (mvPolynomial_eq_zero_of_eq_zero_on_open g hVopen hVne hzero)

/-- Submersion lemma: if a `C¹` map `Φ : (σ → ℂ) → (τ → ℂ)` has surjective Fréchet derivative at
some point `x₀`, then `Set.range Φ` contains a nonempty open set. -/
private lemma exists_nonempty_open_subset_range_of_surjective_fderiv
    {σ τ : Type} [Fintype σ] [Fintype τ]
    {Φ : (σ → ℂ) → (τ → ℂ)} (hΦ : ContDiff ℂ 1 Φ) {x₀ : σ → ℂ}
    (hsurj : Function.Surjective (fderiv ℂ Φ x₀)) :
    ∃ V : Set (τ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ Set.range Φ := by
  obtain ⟨L_lin, hL_lin⟩ :=
    LinearMap.exists_rightInverse_of_surjective (fderiv ℂ Φ x₀).toLinearMap
      (LinearMap.range_eq_top.mpr hsurj)
  let L : (τ → ℂ) →L[ℂ] (σ → ℂ) := L_lin.toContinuousLinearMap
  let Ψ : (τ → ℂ) → (τ → ℂ) := fun y => Φ (x₀ + L y)
  have hΨ_deriv : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) 0 := by
    have h1 : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) x₀ :=
      hΦ.hasStrictFDerivAt (by norm_num)
    have h2 : HasStrictFDerivAt (fun y : τ → ℂ => x₀ + L y) L 0 := by
      simpa using (hasStrictFDerivAt_const x₀ (0 : τ → ℂ)).add L.hasStrictFDerivAt
    have h0 : x₀ + L 0 = x₀ := by simp
    have h1' : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) (x₀ + L 0) := by rwa [h0]
    have h3 : HasStrictFDerivAt Ψ ((fderiv ℂ Φ x₀).comp L) 0 := h1'.comp 0 h2
    have hcomp : (fderiv ℂ Φ x₀).comp L = (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) := by
      ext y j
      have hy := LinearMap.congr_fun hL_lin y
      exact congrFun hy j
    rwa [hcomp] at h3
  let e := hΨ_deriv.toOpenPartialHomeomorph Ψ
  have h0_src : (0 : τ → ℂ) ∈ e.source := hΨ_deriv.mem_toOpenPartialHomeomorph_source
  refine ⟨e.target, e.open_target, ⟨e 0, e.map_source h0_src⟩, ?_⟩
  intro y hy
  exact ⟨x₀ + L (e.symm y), by simpa [Ψ, e] using e.right_inv hy⟩

/-- In the prime spectrum of an integral domain `R`, any constructible set containing the generic
point `⊥` contains a nonempty basic open `D(g)` (`g ≠ 0`). -/
private lemma exists_basicOpen_subset_of_isConstructible_of_bot_mem
    {R : Type*} [CommRing R] [IsDomain R]
    {s : Set (PrimeSpectrum R)} (hs : Topology.IsConstructible s) :
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ s) ∧
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ sᶜ) := by
  let botR : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    constructor
    · intro hbot
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hbot hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact ⟨g, hg0, hgsub⟩
    · intro hnbot
      refine ⟨1, one_ne_zero, fun q _ hqU => ?_⟩
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hqU hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact hnbot (hgsub (by simpa [botR, PrimeSpectrum.mem_basicOpen] using hg0))
  | union s _ t _ hs ht =>
    constructor
    · rintro (h | h)
      · obtain ⟨g, hg0, hsub⟩ := hs.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_left⟩
      · obtain ⟨g, hg0, hsub⟩ := ht.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_right⟩
    · intro h
      have h1 : botR ∉ s := fun hs' => h (Or.inl hs')
      have h2 : botR ∉ t := fun ht' => h (Or.inr ht')
      obtain ⟨g₁, hg₁, hsub₁⟩ := hs.2 h1
      obtain ⟨g₂, hg₂, hsub₂⟩ := ht.2 h2
      refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun q hq => ?_⟩
      rw [PrimeSpectrum.basicOpen_mul] at hq
      rintro (hqs | hqt)
      · exact hsub₁ hq.1 hqs
      · exact hsub₂ hq.2 hqt
  | compl s _ hs =>
    exact ⟨fun h => hs.2 h, fun h => by rw [compl_compl]; exact hs.1 (not_not.mp h)⟩

/-- Chevalley + Nullstellensatz: if the range of a polynomial map `Φ : (σ → ℂ) → (τ → ℂ)`
contains a nonempty open set, then it contains the nonvanishing locus of a nonzero polynomial. -/
private lemma exists_nonzero_poly_subset_range
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ ℂ)
    {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j))) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ y : τ → ℂ, MvPolynomial.aeval y g ≠ 0 →
        y ∈ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j)) := by
  let Φ : (σ → ℂ) → (τ → ℂ) := fun x j => MvPolynomial.aeval x (P j)
  let f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := MvPolynomial.aeval P
  -- Step 1: `f` is injective
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    apply mvPolynomial_eq_zero_of_eq_zero_on_open q hVopen hVne
    intro y hy
    obtain ⟨x, rfl⟩ := hVsub hy
    have hcomp : MvPolynomial.aeval (Φ x) q = MvPolynomial.aeval x (f q) := by
      simp only [f, Φ]
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hq, map_zero]
  -- Step 2: `f.toRingHom` is of finite presentation
  have hf_fp : f.toRingHom.FinitePresentation := by
    let : Algebra (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) := f.toRingHom.toAlgebra
    change (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    have hft : Algebra.FiniteType (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)
    exact Algebra.FinitePresentation.of_finiteType.mp hft
  -- Step 3: By Chevalley's theorem, `Set.range (PrimeSpectrum.comap f.toRingHom)` is constructible
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f.toRingHom)) :=
    PrimeSpectrum.isConstructible_range_comap hf_fp
  let botτ : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let botσ : PrimeSpectrum (MvPolynomial σ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botτ ∈ Set.range (PrimeSpectrum.comap f.toRingHom) := by
    refine ⟨botσ, ?_⟩
    ext q
    simp only [botτ, botσ, PrimeSpectrum.comap, Ideal.mem_comap, Ideal.mem_bot,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun h => hf_inj (h.trans (map_zero f).symm), fun h => h ▸ map_zero f⟩
  -- Step 4: Extract basic open `D(g)` (`g ≠ 0`) inside the range
  obtain ⟨g, hg0, hg_sub⟩ :=
    (exists_basicOpen_subset_of_isConstructible_of_bot_mem hcons).1 hbot_mem
  refine ⟨g, hg0, fun y hy => ?_⟩
  -- Step 5: Lift `m_y = ker (aeval y)` via `comap f` and apply Nullstellensatz
  let ev : MvPolynomial τ ℂ →+* ℂ := (MvPolynomial.aeval y).toRingHom
  have hev_surj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  have hm_max : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  let my : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨RingHom.ker ev, hm_max.isPrime⟩
  have hmy_mem : my ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial τ ℂ))) := by
    simpa [my, ev, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] using hy
  obtain ⟨q, hq⟩ := hg_sub hmy_mem
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.map f.toRingHom (RingHom.ker ev)
  have hI_le : I ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    have : Ideal.comap f.toRingHom q.asIdeal = RingHom.ker ev := congrArg PrimeSpectrum.asIdeal hq
    exact this.ge
  have hI_ne_top : I ≠ ⊤ := fun htop => q.isPrime.ne_top (top_le_iff.mp (htop ▸ hI_le))
  have hzl_ne : (MvPolynomial.zeroLocus ℂ I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I, hemp,
        MvPolynomial.vanishingIdeal_empty]
    have h1 : (1 : MvPolynomial σ ℂ) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact hI_ne_top (Ideal.eq_top_of_isUnit_mem I hk isUnit_one)
  obtain ⟨x, hx⟩ := hzl_ne
  refine ⟨x, funext fun j => ?_⟩
  have hj_ker : MvPolynomial.X j - MvPolynomial.C (y j) ∈ RingHom.ker ev := by
    simp [ev, RingHom.mem_ker]
  have hj_I : P j - MvPolynomial.C (y j) ∈ I := by
    have hmem : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ I :=
      Ideal.mem_map_of_mem f.toRingHom hj_ker
    have heq : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) = P j - MvPolynomial.C (y j) := by
      simp [f]
    rwa [heq] at hmem
  have hj_eval := hx (P j - MvPolynomial.C (y j)) hj_I
  simp only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hj_eval
  exact hj_eval

/-! ## Part 3: Surjective Jacobian for Rank-`m₃` Parameterization Above Critical Range -/

private lemma poly_eval_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

/-- Bivariate polynomial vanishing lemma: if `M : Fin m₁ → Fin m₂ → ℂ` satisfies
`M b_s = 0`, `Mᵀ a_s = 0`, and `a_tᵀ M b_t = 0` for all `t : Fin m₃`, where
`x_t = t + 1`, `y_t = (t + 1)^(m₁ - 1)`, `a_t = (x_t^i)`, `b_t = (y_t^j)`, and
`2 ≤ m₁`, `2 ≤ m₂`, `(m₁ - 1) * (m₂ - 1) < m₃`, then `M = 0`. -/
private lemma bivariate_vanishing_lemma {m₁ m₂ m₃ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hcrit : (m₁ - 1) * (m₂ - 1) < m₃)
    (s : Fin m₃) (M : Fin m₁ → Fin m₂ → ℂ)
    (hcol : ∀ i : Fin m₁, ∑ j : Fin m₂, M i j * ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0)
    (hrow : ∀ j : Fin m₂, ∑ i : Fin m₁, M i j * (s.val + 1 : ℂ) ^ i.val = 0)
    (hpt : ∀ t : Fin m₃, ∑ i : Fin m₁, ∑ j : Fin m₂,
      M i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0) :
    ∀ i j, M i j = 0 := by
  let x : Fin m₃ → ℂ := fun t => (t.val + 1 : ℂ)
  let y : Fin m₃ → ℂ := fun t => (x t) ^ (m₁ - 1)
  let Pj : Fin m₂ → Polynomial ℂ := fun j =>
    ∑ i : Fin m₁, Polynomial.C (M i j) * Polynomial.X ^ i.val
  have hPj_eval : ∀ (j : Fin m₂) (u : ℂ),
      (Pj j).eval u = ∑ i : Fin m₁, M i j * u ^ i.val := by
    intro j u
    simp [Pj, poly_eval_sum]
  have hPj_coeff_lt : ∀ (j : Fin m₂) (i : Fin m₁), (Pj j).coeff i.val = M i j := by
    intro j i
    simp only [Pj, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      have : i.val ≠ i'.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPj_coeff_ge : ∀ (j : Fin m₂) (d : ℕ), m₁ ≤ d → (Pj j).coeff d = 0 := by
    intro j d hd
    simp only [Pj, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : d ≠ i.val := by omega
    simp [this]
  have hdvd_X : ∀ j : Fin m₂, (Polynomial.X - Polynomial.C (x s)) ∣ Pj j := by
    intro j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, hPj_eval]
    exact hrow j
  choose Qj hQj using hdvd_X
  have hlin_ne0 : (Polynomial.X - Polynomial.C (x s) : Polynomial ℂ) ≠ 0 :=
    (Polynomial.monic_X_sub_C (x s)).ne_zero
  have hQj_coeff_ge : ∀ (j : Fin m₂) (d : ℕ), m₁ - 1 ≤ d → (Qj j).coeff d = 0 := by
    intro j d hd
    by_cases hQ0 : Qj j = 0
    · simp [hQ0]
    · have hPj_ne0 : Pj j ≠ 0 := by
        rw [hQj j]
        exact mul_ne_zero hlin_ne0 hQ0
      have hPj_deg : (Pj j).natDegree < m₁ := by
        by_contra hge
        push Not at hge
        have hlc : (Pj j).coeff (Pj j).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPj_ne0
        exact hlc (hPj_coeff_ge j _ hge)
      have hmul_deg : (Pj j).natDegree = 1 + (Qj j).natDegree := by
        rw [hQj j, Polynomial.natDegree_mul hlin_ne0 hQ0, Polynomial.natDegree_X_sub_C]
      have hQ_deg : (Qj j).natDegree < d := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hQ_deg
  let Q : Polynomial (Polynomial ℂ) :=
    ∑ j : Fin m₂, Polynomial.C (Qj j) * Polynomial.X ^ j.val
  have hQ_coeff_lt : ∀ j : Fin m₂, Q.coeff j.val = Qj j := by
    intro j
    simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have : j.val ≠ j'.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQ_coeff_ge : ∀ d : ℕ, m₂ ≤ d → Q.coeff d = 0 := by
    intro d hd
    simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : d ≠ j.val := by omega
    simp [this]
  have hQ_root : Q.eval (Polynomial.C (y s)) = 0 := by
    have hmul : (Polynomial.X - Polynomial.C (x s)) * Q.eval (Polynomial.C (y s)) = 0 := by
      apply AddMonoidAlgebra.ext
      ext d
      simp only [Q, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum, Polynomial.coeff_zero]
      have hrew : ∑ j : Fin m₂, (Polynomial.X - Polynomial.C (x s)) *
          (Qj j * Polynomial.C (y s) ^ j.val) =
          ∑ j : Fin m₂, Pj j * Polynomial.C ((y s) ^ j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← hQj j]
        simp only [y, map_pow]
      rw [hrew, poly_coeff_sum]
      by_cases hd : d < m₁
      · have : ∑ j : Fin m₂, (Pj j * Polynomial.C ((y s) ^ j.val)).coeff d =
            ∑ j : Fin m₂, M ⟨d, hd⟩ j * (y s) ^ j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_mul_C, hPj_coeff_lt j ⟨d, hd⟩]
        rw [this]
        exact hcol ⟨d, hd⟩
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_mul_C, hPj_coeff_ge j d (by omega), zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_left hlin_ne0
  have hdvd_Y : (Polynomial.X - Polynomial.C (Polynomial.C (y s))) ∣ Q := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    exact hQ_root
  obtain ⟨R, hR⟩ := hdvd_Y
  have hlinY_ne0 : (Polynomial.X - Polynomial.C (Polynomial.C (y s)) :
      Polynomial (Polynomial ℂ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C (Polynomial.C (y s))).ne_zero
  have hR_coeff_ge : ∀ d : ℕ, m₂ - 1 ≤ d → R.coeff d = 0 := by
    intro d hd
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hQ_ne0 : Q ≠ 0 := by
        rw [hR]
        exact mul_ne_zero hlinY_ne0 hR0
      have hQ_deg : Q.natDegree < m₂ := by
        by_contra hge
        push Not at hge
        have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
        exact hlc (hQ_coeff_ge _ hge)
      have hmul_deg : Q.natDegree = 1 + R.natDegree := by
        rw [hR, Polynomial.natDegree_mul hlinY_ne0 hR0, Polynomial.natDegree_X_sub_C]
      have hR_deg : R.natDegree < d := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hR_deg
  -- Downward induction: every coefficient `R.coeff j` has `coeff i = 0` for `i ≥ m₁ - 1`
  have hR_rec : ∀ j : ℕ, R.coeff j = Q.coeff (j + 1) + Polynomial.C (y s) * R.coeff (j + 1) := by
    intro j
    have hcoeff : Q.coeff (j + 1) =
        ((Polynomial.X - Polynomial.C (Polynomial.C (y s))) * R).coeff (j + 1) := by
      rw [hR]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
    linear_combination -hcoeff
  have hR_inner_ge : ∀ (k : ℕ) (j : ℕ), m₂ - 1 ≤ j + k →
      ∀ d : ℕ, m₁ - 1 ≤ d → (R.coeff j).coeff d = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj d _
      rw [hR_coeff_ge j (by omega), Polynomial.coeff_zero]
    | succ k ih =>
      intro j hj d hd
      rw [hR_rec j, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 : (Q.coeff (j + 1)).coeff d = 0 := by
        by_cases hj1 : j + 1 < m₂
        · rw [hQ_coeff_lt ⟨j + 1, hj1⟩]
          exact hQj_coeff_ge ⟨j + 1, hj1⟩ d hd
        · rw [hQ_coeff_ge (j + 1) (by omega), Polynomial.coeff_zero]
      have h2 : (R.coeff (j + 1)).coeff d = 0 := ih (j + 1) (by omega) d hd
      rw [h1, h2, mul_zero, add_zero]
  have hR_inner_bound : ∀ (j d : ℕ), m₁ - 1 ≤ d → (R.coeff j).coeff d = 0 := by
    intro j d hd
    exact hR_inner_ge (m₂ - 1) j (by omega) d hd
  -- Substitute `Y = X ^ (m₁ - 1)` into `R`
  let r_uni : Polynomial ℂ := R.eval (Polynomial.X ^ (m₁ - 1))
  have hR_as_sum : R = ∑ j : Fin (m₂ - 1), Polynomial.C (R.coeff j.val) * Polynomial.X ^ j.val := by
    apply AddMonoidAlgebra.ext
    ext d
    simp only [poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hd : d < m₂ - 1
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro j _ hne
        have : d ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hR_coeff_ge d (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have : d ≠ j.val := by omega
      simp [this]
  have hr_uni_sum : r_uni =
      ∑ j : Fin (m₂ - 1), R.coeff j.val * Polynomial.X ^ ((m₁ - 1) * j.val) := by
    conv_lhs => rw [show r_uni = R.eval (Polynomial.X ^ (m₁ - 1)) from rfl, hR_as_sum]
    simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
  have hr_uni_coeff : ∀ (i : Fin (m₁ - 1)) (j : Fin (m₂ - 1)),
      r_uni.coeff (i.val + (m₁ - 1) * j.val) = (R.coeff j.val).coeff i.val := by
    intro i j
    rw [hr_uni_sum, poly_coeff_sum]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_mul_X_pow']
      simp
    · intro j' _ hne
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · have hgt : j'.val < j.val := by
          by_contra hnot
          push Not at hnot
          have hgt' : j.val < j'.val := lt_of_le_of_ne hnot (fun h => hne (Fin.ext h.symm))
          have : (m₁ - 1) * (j.val + 1) ≤ (m₁ - 1) * j'.val :=
            Nat.mul_le_mul_left _ hgt'
          have : i.val + (m₁ - 1) * j.val < (m₁ - 1) * (j.val + 1) := by
            rw [mul_add, mul_one]; omega
          omega
        have hdiff : m₁ - 1 ≤ i.val + (m₁ - 1) * j.val - (m₁ - 1) * j'.val := by
          have : (m₁ - 1) * (j'.val + 1) ≤ (m₁ - 1) * j.val :=
            Nat.mul_le_mul_left _ hgt
          rw [mul_add, mul_one] at this
          omega
        exact hR_inner_bound j'.val _ hdiff
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  have hr_uni_coeff_ge : ∀ d : ℕ, (m₁ - 1) * (m₂ - 1) ≤ d → r_uni.coeff d = 0 := by
    intro d hd
    rw [hr_uni_sum, poly_coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · have hjle : (m₁ - 1) * (j.val + 1) ≤ (m₁ - 1) * (m₂ - 1) :=
        Nat.mul_le_mul_left _ j.isLt
      rw [mul_add, mul_one] at hjle
      exact hR_inner_bound j.val _ (by omega)
    · rfl
  -- Evaluate `r_uni` at `x t` for `t ≠ s`
  have hr_uni_eval : ∀ t : Fin m₃, t ≠ s → r_uni.eval (x t) = 0 := by
    intro t hts
    have hprod : (x t - x s) * (y t - y s) * r_uni.eval (x t) = 0 := by
      have hQ_eval_t : (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
          (y t - y s) * r_uni.eval (x t) := by
        rw [hR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
      have hQ_eval_t2 : (x t - x s) * (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
          ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val := by
        have hstep1 : (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
            ∑ j : Fin m₂, (Qj j).eval (x t) * (y t) ^ j.val := by
          simp only [Q, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, y]
        rw [hstep1, Finset.mul_sum]
        calc ∑ j : Fin m₂, (x t - x s) * ((Qj j).eval (x t) * (y t) ^ j.val)
            = ∑ j : Fin m₂, (Pj j).eval (x t) * (y t) ^ j.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hval : (Pj j).eval (x t) = (x t - x s) * (Qj j).eval (x t) := by
                rw [hQj j, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
              rw [hval, mul_assoc]
          _ = ∑ j : Fin m₂, ∑ i : Fin m₁, M i j * (x t) ^ i.val * (y t) ^ j.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hPj_eval, Finset.sum_mul]
          _ = ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val :=
              Finset.sum_comm
      calc (x t - x s) * (y t - y s) * r_uni.eval (x t)
          = (x t - x s) * ((y t - y s) * r_uni.eval (x t)) := by ring
        _ = (x t - x s) * (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) := by rw [← hQ_eval_t]
        _ = ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val := hQ_eval_t2
        _ = 0 := hpt t
    have hx_ne : x t - x s ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      dsimp only [x] at heq
      have hnat : (t.val + 1 : ℕ) = (s.val + 1 : ℕ) := by
        exact_mod_cast heq
      exact hts (Fin.ext (by omega))
    have hy_ne : y t - y s ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      have hnat : (t.val + 1 : ℕ) ^ (m₁ - 1) = (s.val + 1 : ℕ) ^ (m₁ - 1) := by
        have hcast : (((t.val + 1 : ℕ) ^ (m₁ - 1) : ℕ) : ℂ) =
            (((s.val + 1 : ℕ) ^ (m₁ - 1) : ℕ) : ℂ) := by
          simpa [y, x] using heq
        exact Nat.cast_injective hcast
      have hbase : t.val + 1 = s.val + 1 := Nat.pow_left_injective (by omega) hnat
      exact hts (Fin.ext (by omega))
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hx_ne hy_ne)
  -- Too many distinct roots forces `r_uni = 0`
  have hr_uni_zero : r_uni = 0 := by
    by_contra hne
    have hdeg : r_uni.natDegree < (m₁ - 1) * (m₂ - 1) := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hr_uni_coeff_ge _ hge)
    have hx_inj : Function.Injective x := by
      intro a b hab
      dsimp only [x] at hab
      have hnat : (a.val + 1 : ℕ) = (b.val + 1 : ℕ) := by exact_mod_cast hab
      exact Fin.ext (by omega)
    let S : Finset ℂ := (Finset.univ.erase s).image x
    have hS_card : S.card = m₃ - 1 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin]
    have hS_sub : S ⊆ r_uni.roots.toFinset := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hr_uni_eval t (Finset.ne_of_mem_erase ht)
    have hle1 : S.card ≤ r_uni.roots.toFinset.card := Finset.card_le_card hS_sub
    have hle2 : r_uni.roots.toFinset.card ≤ r_uni.roots.card := Multiset.toFinset_card_le _
    have hle3 : r_uni.roots.card ≤ r_uni.natDegree := Polynomial.card_roots' r_uni
    omega
  -- Unwind: `r_uni = 0 ⇒ R = 0 ⇒ Q = 0 ⇒ Qj = 0 ⇒ Pj = 0 ⇒ M = 0`
  have hR_zero : R = 0 := by
    apply AddMonoidAlgebra.ext
    ext j i
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_cases hj : j < m₂ - 1
    · by_cases hi : i < m₁ - 1
      · have h := hr_uni_coeff ⟨i, hi⟩ ⟨j, hj⟩
        rw [hr_uni_zero, Polynomial.coeff_zero] at h
        exact h.symm
      · exact hR_inner_bound j i (by omega)
    · rw [hR_coeff_ge j (by omega), Polynomial.coeff_zero]
  have hQ_zero : Q = 0 := by rw [hR, hR_zero, mul_zero]
  intro i j
  have hQj_zero : Qj j = 0 := by
    rw [← hQ_coeff_lt j, hQ_zero, Polynomial.coeff_zero]
  have hPj_zero : Pj j = 0 := by rw [hQj j, hQj_zero, mul_zero]
  rw [← hPj_coeff_lt j i, hPj_zero, Polynomial.coeff_zero]

private abbrev ParamIdx (m₁ m₂ m₃ : ℕ) : Type :=
  (Fin m₃ × Fin m₁) ⊕ (Fin m₃ × Fin m₂) ⊕ (Fin m₃ × Fin m₃)

private abbrev TensorIdx (m₁ m₂ m₃ : ℕ) : Type :=
  Fin m₁ × Fin m₂ × Fin m₃

private noncomputable def rankParamPoly (m₁ m₂ m₃ : ℕ) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ParamIdx m₁ m₂ m₃) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin m₃,
      MvPolynomial.X (Sum.inl (t, i)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, j))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private noncomputable def rankParamMap (m₁ m₂ m₃ : ℕ) :
    (ParamIdx m₁ m₂ m₃ → ℂ) → (TensorIdx m₁ m₂ m₃ → ℂ) :=
  fun p idx => MvPolynomial.aeval p (rankParamPoly m₁ m₂ m₃ idx)

private lemma rankParamMap_eval {m₁ m₂ m₃ : ℕ} (p : ParamIdx m₁ m₂ m₃ → ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    rankParamMap m₁ m₂ m₃ p (i, j, k) = ∑ t : Fin m₃,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) := by
  simp [rankParamMap, rankParamPoly]

private lemma rankParamMap_contDiff (m₁ m₂ m₃ : ℕ) :
    ContDiff ℂ 1 (rankParamMap m₁ m₂ m₃) := by
  rw [contDiff_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ → ℂ => rankParamMap m₁ m₂ m₃ p (i, j, k)) =
      fun p => ∑ t : Fin m₃,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  refine ContDiff.sum fun t _ => ?_
  exact ((contDiff_apply ℂ (fun _ => ℂ) (Sum.inl (t, i))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inl (t, j))))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inr (t, k))))

private def rankParamBase (m₁ m₂ m₃ : ℕ) : ParamIdx m₁ m₂ m₃ → ℂ := fun
  | Sum.inl (t, i) => (t.val + 1 : ℂ) ^ i.val
  | Sum.inr (Sum.inl (t, j)) => ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val
  | Sum.inr (Sum.inr (t, k)) => if t = k then 1 else 0

private noncomputable def rankParamDerivLin (m₁ m₂ m₃ : ℕ) :
    (ParamIdx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
    let p₀ := rankParamBase m₁ m₂ m₃
    let ⟨i, j, k⟩ := idx
    ∑ t : Fin m₃,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k))))
  map_add' u v := by
    ext ⟨i, j, k⟩
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  map_smul' c v := by
    ext ⟨i, j, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private noncomputable def rankParamDeriv (m₁ m₂ m₃ : ℕ) :
    (ParamIdx m₁ m₂ m₃ → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin m₁ m₂ m₃).toContinuousLinearMap

private lemma rankParam_hasFDerivAt (m₁ m₂ m₃ : ℕ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃) (rankParamDeriv m₁ m₂ m₃) (rankParamBase m₁ m₂ m₃) := by
  let p₀ := rankParamBase m₁ m₂ m₃
  let D := rankParamDeriv m₁ m₂ m₃
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv m₁ m₂ m₃ = D from rfl, hDeq, hasFDerivAt_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ → ℂ => rankParamMap m₁ m₂ m₃ p (i, j, k)) =
      fun p => ∑ t : Fin m₃,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  let Lterm : Fin m₃ → ((ParamIdx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ) := fun t =>
    (p₀ (Sum.inr (Sum.inr (t, k))) •
      (p₀ (Sum.inr (Sum.inl (t, j))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inl (t, i)) +
       p₀ (Sum.inl (t, i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inl (t, j))))) +
    (p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j)))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inr (t, k)))
  have hterm : ∀ t : Fin m₃,
      HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ → ℂ =>
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
        (Lterm t) p₀ := by
    intro t
    have ha : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ → ℂ => p (Sum.inl (t, i)))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inl (t, i))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inl (t, i))).hasFDerivAt
    have hb : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ → ℂ => p (Sum.inr (Sum.inl (t, j))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inl (t, j)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inl (t, j)))).hasFDerivAt
    have hc : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ → ℂ => p (Sum.inr (Sum.inr (t, k))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inr (t, k)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inr (t, k)))).hasFDerivAt
    have habc := (ha.mul hb).mul hc
    have hL : Lterm t =
        (((fun p : ParamIdx m₁ m₂ m₃ → ℂ => p (Sum.inl (t, i))) *
          (fun p : ParamIdx m₁ m₂ m₃ → ℂ => p (Sum.inr (Sum.inl (t, j))))) p₀ •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inr (t, k))) +
          p₀ (Sum.inr (Sum.inr (t, k))) •
            (p₀ (Sum.inl (t, i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inr (Sum.inl (t, j))) +
            p₀ (Sum.inr (Sum.inl (t, j))) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ => ℂ) (Sum.inl (t, i)))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
      ring
    rw [hL]
    exact habc
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m₃))) (fun t _ => hterm t)
  have hLeq : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin m₃, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sum_apply,
      Lterm, add_apply, smul_apply, smul_eq_mul]
    change ∑ t : Fin m₃,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k)))) = _
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLeq]
  exact hsum

private lemma rankParamDeriv_surjective {m₁ m₂ m₃ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hcrit : (m₁ - 1) * (m₂ - 1) < m₃) :
    Function.Surjective (rankParamDeriv m₁ m₂ m₃) := by
  let D := rankParamDeriv m₁ m₂ m₃
  let p₀ := rankParamBase m₁ m₂ m₃
  show Function.Surjective D.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range D.toLinearMap)
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot] at hW
    exact hne (by simpa using hW.sup_eq_top)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let projW : (TensorIdx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] W :=
    Submodule.projectionOnto W (LinearMap.range D.toLinearMap) hW.symm
  have hprojW_D : ∀ v : ParamIdx m₁ m₂ m₃ → ℂ, projW (D v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hW.symm ⟨D v, ⟨v, rfl⟩⟩
  have hprojW_w : projW w = ⟨w, hwW⟩ :=
    Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩
  have hne_pair : (⟨w, hwW⟩ : W) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace ℂ W
  have hex_coord : ∃ idx, B.repr ⟨w, hwW⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_pair (B.repr.injective (by ext idx; simp [hall idx]))
  obtain ⟨bidx, hbidx⟩ := hex_coord
  let ψ : W →ₗ[ℂ] ℂ := B.coord bidx
  have hψ : ψ ⟨w, hwW⟩ ≠ 0 := hbidx
  let φ : (TensorIdx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := ψ.comp projW
  have hφ_w : φ w ≠ 0 := by simpa [φ, hprojW_w] using hψ
  have hφ_D : ∀ v : ParamIdx m₁ m₂ m₃ → ℂ, φ (D v) = 0 := fun v => by simp [φ, hprojW_D v]
  let M : Fin m₃ → Fin m₁ → Fin m₂ → ℂ := fun s i j => φ (Pi.single (i, j, s) 1)
  have hφ_expand : ∀ y : TensorIdx m₁ m₂ m₃ → ℂ,
      φ y = ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃, M k i j * y (i, j, k) := by
    intro y
    have hy : y = ∑ p : TensorIdx m₁ m₂ m₃, y p • Pi.single p (1 : ℂ) := by
      ext p
      rw [Finset.sum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Pi.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd (Finset.mem_univ p) h
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp [M, mul_comm]
  have hM_zero : ∀ s i j, M s i j = 0 := by
    intro s
    have hcol : ∀ i : Fin m₁,
        ∑ j : Fin m₂, M s i j * ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro i
      have h0 := hφ_D (Pi.single (Sum.inl (s, i)) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i' j k, D (Pi.single (Sum.inl (s, i)) 1) (i', j, k) =
          if i' = i ∧ k = s then ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i' j k
        change ∑ t : Fin m₃,
          ((Pi.single (Sum.inl (s, i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inl (t, i')) *
            p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) *
            (Pi.single (Sum.inl (s, i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inl (t, j))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) * p₀ (Sum.inr (Sum.inl (t, j))) *
            (Pi.single (Sum.inl (s, i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s]
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, Sum.inl.injEq, Prod.mk.injEq, true_and]
          by_cases hi : i' = i <;> by_cases hk : k = s <;>
            simp [hi, hk]
          intro h; exact absurd h.symm hk
        · intro t _ hts
          have h1 : (Sum.inl (t, i') : ParamIdx m₁ m₂ m₃) ≠ Sum.inl (s, i) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h1]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hcalc : ∑ i' : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃,
          M k i' j * D (Pi.single (Sum.inl (s, i)) 1) (i', j, k) =
          ∑ j : Fin m₂, M s i j * ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val := by
        simp_rw [hDval]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro k _ hks; simp [hks]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      exact hcalc.symm.trans h0
    have hrow : ∀ j : Fin m₂,
        ∑ i : Fin m₁, M s i j * (s.val + 1 : ℂ) ^ i.val = 0 := by
      intro j
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inl (s, j))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j' k, D (Pi.single (Sum.inr (Sum.inl (s, j))) 1) (i, j', k) =
          if j' = j ∧ k = s then (s.val + 1 : ℂ) ^ i.val else 0 := by
        intro i j' k
        change ∑ t : Fin m₃,
          ((Pi.single (Sum.inr (Sum.inl (s, j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inl (t, i)) *
            p₀ (Sum.inr (Sum.inl (t, j'))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) *
            (Pi.single (Sum.inr (Sum.inl (s, j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inl (t, j'))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j'))) *
            (Pi.single (Sum.inr (Sum.inl (s, j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s]
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, zero_add, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, true_and]
          by_cases hj : j' = j <;> by_cases hk : k = s <;>
            simp [hj, hk]
          intro h; exact absurd h.symm hk
        · intro t _ hts
          have h2 : (Sum.inr (Sum.inl (t, j')) : ParamIdx m₁ m₂ m₃) ≠ Sum.inr (Sum.inl (s, j)) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h2]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hcalc : ∑ i : Fin m₁, ∑ j' : Fin m₂, ∑ k : Fin m₃,
          M k i j' * D (Pi.single (Sum.inr (Sum.inl (s, j))) 1) (i, j', k) =
          ∑ i : Fin m₁, M s i j * (s.val + 1 : ℂ) ^ i.val := by
        simp_rw [hDval]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro k _ hks; simp [hks]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun k _ => by simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      exact hcalc.symm.trans h0
    have hpt : ∀ t : Fin m₃, ∑ i : Fin m₁, ∑ j : Fin m₂,
        M s i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro t
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inr (t, s))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j k, D (Pi.single (Sum.inr (Sum.inr (t, s))) 1) (i, j, k) =
          if k = s then (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i j k
        change ∑ t' : Fin m₃,
          ((Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inl (t', i)) *
            p₀ (Sum.inr (Sum.inl (t', j))) * p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inl (t', j))) *
            p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) * p₀ (Sum.inr (Sum.inl (t', j))) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ → ℂ) (Sum.inr (Sum.inr (t', k)))) = _
        rw [Finset.sum_eq_single t]
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, zero_add, Sum.inr.injEq, Prod.mk.injEq, true_and]
          by_cases hk : k = s <;> simp [hk]
        · intro t' _ ht'
          have h3 : (Sum.inr (Sum.inr (t', k)) : ParamIdx m₁ m₂ m₃) ≠ Sum.inr (Sum.inr (t, s)) := fun h => by
            cases h; exact ht' rfl
          simp [Pi.single_eq_of_ne h3]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hcalc : ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃,
          M k i j * D (Pi.single (Sum.inr (Sum.inr (t, s))) 1) (i, j, k) =
          ∑ i : Fin m₁, ∑ j : Fin m₂,
            M s i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val := by
        simp_rw [hDval]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single s]
        · simp [mul_assoc]
        · intro k _ hks; simp [hks]
        · intro h; exact absurd (Finset.mem_univ s) h
      exact hcalc.symm.trans h0
    exact bivariate_vanishing_lemma hm₁ hm₂ hcrit s (M s) hcol hrow hpt
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => by rw [hM_zero k i j, zero_mul]

/-- Above the critical range with `2 ≤ m₁`, `2 ≤ m₂`, there is a dense open set of 3-tensors
of CP rank at most `m₃`. -/
private lemma dense_open_cprank_le_m3 {m₁ m₂ m₃ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hcrit : (m₁ - 1) * (m₂ - 1) < m₃) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ m₃ := by
  have hsurj : Function.Surjective (fderiv ℂ (rankParamMap m₁ m₂ m₃) (rankParamBase m₁ m₂ m₃)) := by
    rw [(rankParam_hasFDerivAt m₁ m₂ m₃).fderiv]
    exact rankParamDeriv_surjective hm₁ hm₂ hcrit
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    exists_nonempty_open_subset_range_of_surjective_fderiv (rankParamMap_contDiff m₁ m₂ m₃) hsurj
  obtain ⟨g, hg0, hg_sub⟩ :=
    exists_nonzero_poly_subset_range (rankParamPoly m₁ m₂ m₃) hVopen hVne hVsub
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg0
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  obtain ⟨p, hp⟩ := hg_sub y hyU
  let term : Fin m₃ → Holor ℂ [m₁, m₂, m₃] := fun t =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], hi⟩ => p (Sum.inl (t, ⟨i, (List.forall₂_cons.mp hi).1⟩))
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], hj⟩ => p (Sum.inr (Sum.inl (t, ⟨j, (List.forall₂_cons.mp hj).1⟩)))
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => p (Sum.inr (Sum.inr (t, ⟨k, (List.forall₂_cons.mp hk).1⟩)))
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ t : Fin m₃, Holor.CPRankMax1 (term t) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : e y = ∑ t : Fin m₃, term t := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ t : Fin m₃, term t) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ t : Fin m₃, term t (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply]
    have hy_eq : e y (idx3Equiv m₁ m₂ m₃ (i, j, k)) = rankParamMap m₁ m₂ m₃ p (i, j, k) := by
      rw [← hp]
      exact congrArg (rankParamMap m₁ m₂ m₃ p) ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))
    rw [hy_eq, rankParamMap_eval, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    ring
  have hmax : ∀ S : Finset (Fin m₃), Holor.CPRankMax S.card (∑ t ∈ S, term t) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht]
      exact Holor.CPRankMax.succ S.card (term t) (∑ x ∈ S, term x) (hterm_r1 t) ih
  have hspec : Holor.CPRankMax m₃ (e y) := by
    rw [hsum]
    simpa [Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec

end Helpers

/--
Above the critical range, a generic tensor of format $(m_1, m_2, m_3)$ has rank
$\min(m_3, m_1m_2)$ [Fri12, (5.1)].
-/
theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ} (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) := by
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ := dense_open_cprank_ge_min m₁ m₂ m₃
  by_cases hle : m₁ * m₂ ≤ m₃
  · refine ⟨U₁, hU₁_open, hU₁_dense, fun T hT => ?_⟩
    have hge : min m₃ (m₁ * m₂) ≤ T.cprank := hU₁_ge T hT
    have hle' : T.cprank ≤ min m₃ (m₁ * m₂) := by
      rw [Nat.min_eq_right hle]
      exact cprank_le_mul_first_two T
    exact le_antisymm hle' hge
  · push Not at hle
    have hm₁ : 2 ≤ m₁ := by
      by_contra hlt
      have hm1 : m₁ = 1 := by omega
      rw [hm1, one_mul] at hle
      omega
    have hm₂ : 2 ≤ m₂ := by omega
    obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ := dense_open_cprank_le_m3 hm₁ hm₂ h
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
      hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
    have hge : min m₃ (m₁ * m₂) ≤ T.cprank := hU₁_ge T hT.1
    have hle' : T.cprank ≤ min m₃ (m₁ * m₂) := by
      rw [Nat.min_eq_left (le_of_lt hle)]
      exact hU₂_le T hT.2
    exact le_antisymm hle' hge

end Arxiv.«0805.3777»
