module

public import Solution.Shared

@[expose] public section

namespace Arxiv.«0805.3777»

section Helpers

/-! ## Part 1: 3-Tensor Indexing & Polynomial Non-Dominance (Dimension-Count Lower Bound) -/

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

private abbrev TensorIdx (m₁ m₂ m₃ : ℕ) : Type :=
  Fin m₁ × Fin m₂ × Fin m₃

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

/-- Algebraic dimension-count non-dominance: for any polynomial map `P : τ → MvPolynomial σ ℂ`
with `Fintype.card σ < Fintype.card τ`, there exists a nonzero polynomial `g : MvPolynomial τ ℂ`
vanishing identically on the image of `P`. -/
private lemma exists_nonzero_poly_vanishing_on_range_of_card_lt
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (hcard : Fintype.card σ < Fintype.card τ)
    (P : τ → MvPolynomial σ ℂ) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ x : σ → ℂ, MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g = 0 := by
  set N := Fintype.card σ
  set M := Fintype.card τ
  set d := (Finset.univ.sup fun j : τ => (P j).totalDegree) + 1
  have hd_pos : 1 ≤ d := by omega
  have hP_deg : ∀ j : τ, (P j).totalDegree ≤ d := fun j =>
    le_trans (Finset.le_sup (f := fun j : τ => (P j).totalDegree) (Finset.mem_univ j)) (by omega)
  set D := (M * d + 1) ^ N + 1
  have hD_pos : 1 ≤ D := by omega
  set B := M * D * d + 1
  have hdim_lt : B ^ N < D ^ M := by
    have hB_le : B ≤ (M * d + 1) * D := by
      dsimp only [B]
      nlinarith
    have hstep1 : B ^ N ≤ ((M * d + 1) * D) ^ N := Nat.pow_le_pow_left hB_le N
    have hstep2 : ((M * d + 1) * D) ^ N = (M * d + 1) ^ N * D ^ N := mul_pow _ _ _
    have hstep3 : (M * d + 1) ^ N * D ^ N < D * D ^ N := by
      have hDN_pos : 0 < D ^ N := Nat.pow_pos (by omega)
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDN_pos
    have hstep4 : D * D ^ N = D ^ (N + 1) := by rw [pow_succ']
    have hstep5 : D ^ (N + 1) ≤ D ^ M := Nat.pow_le_pow_right (by omega) hcard
    omega
  -- Construct the linear map from box-degree `< D` polynomials in `τ` to box-degree `< B`
  -- coefficients in `σ`
  let mon : (τ → Fin D) → MvPolynomial τ ℂ := fun e =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (e j).val) 1
  let L : ((τ → Fin D) → ℂ) →ₗ[ℂ] ((σ → Fin B) → ℂ) :=
    { toFun := fun c k =>
        (MvPolynomial.aeval P (∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => (k i).val)
      map_add' := fun c₁ c₂ => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (c₁ e + c₂ e) * mon e =
            (∑ e : τ → Fin D, MvPolynomial.C (c₁ e) * mon e) +
            (∑ e : τ → Fin D, MvPolynomial.C (c₂ e) * mon e) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by rw [map_add, add_mul]
        simp only [Pi.add_apply]
        rw [hsum, map_add]
        rfl
      map_smul' := fun a c => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (a * c e) * mon e =
            MvPolynomial.C a * ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by rw [map_mul, mul_assoc]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hsum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul] }
  have hfinrank : Module.finrank ℂ ((σ → Fin B) → ℂ) < Module.finrank ℂ ((τ → Fin D) → ℂ) := by
    simp only [Module.finrank_pi, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    exact hdim_lt
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinrank
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hcL, hcne⟩ := hnot_inj
  let g : MvPolynomial τ ℂ := ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e
  refine ⟨g, ?_, ?_⟩
  · -- Show `g ≠ 0`
    intro hg0
    apply hcne
    ext e₀
    have hcoeff : g.coeff (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) = c e₀ := by
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, mon,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ he
        have hne_fs : (Finsupp.equivFunOnFinite.symm fun j => (e j).val) ≠
            (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) := by
          intro heq
          apply he
          ext j
          exact congrFun (Finsupp.equivFunOnFinite.symm.injective heq) j
        simp [hne_fs]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    rw [← hcoeff, hg0]
    rfl
  · -- Show `MvPolynomial.aeval P g = 0`, hence `g` vanishes on `range P`
    have hfg : MvPolynomial.aeval P g = 0 := by
      have hdeg_g : (MvPolynomial.aeval P g).totalDegree ≤ M * D * d := by
        have hmon_deg : ∀ e : τ → Fin D,
            (MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro e
          have heval : MvPolynomial.aeval P (mon e) = ∏ j : τ, P j ^ (e j).val := by
            simp only [mon, MvPolynomial.aeval_monomial, map_one, one_mul]
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            refine Finset.prod_congr rfl fun j _ => rfl
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, heval]
          calc (MvPolynomial.C (c e) * ∏ j : τ, P j ^ (e j).val).totalDegree
              ≤ (MvPolynomial.C (c e)).totalDegree + (∏ j : τ, P j ^ (e j).val).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = (∏ j : τ, P j ^ (e j).val).totalDegree := by simp
            _ ≤ ∑ j : τ, (P j ^ (e j).val).totalDegree := by
                have hprod_deg : ∀ (S : Finset τ),
                    (∏ j ∈ S, P j ^ (e j).val).totalDegree ≤
                      ∑ j ∈ S, (P j ^ (e j).val).totalDegree := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp
                  | insert j S hj ih =>
                    rw [Finset.prod_insert hj, Finset.sum_insert hj]
                    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
                exact hprod_deg Finset.univ
            _ ≤ ∑ j : τ, (e j).val * (P j).totalDegree :=
                Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
            _ ≤ ∑ _j : τ, D * d :=
                Finset.sum_le_sum fun j _ =>
                  Nat.mul_le_mul (le_of_lt (e j).isLt) (hP_deg j)
            _ = M * (D * d) := by
                simp [M]
            _ = M * D * d := by ring
        have hsum_deg : ∀ (S : Finset (τ → Fin D)),
            (∑ e ∈ S, MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert e S he ih =>
            rw [Finset.sum_insert he]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hmon_deg e) ih)
        rw [map_sum]
        exact hsum_deg Finset.univ
      apply MvPolynomial.ext
      intro s
      change (MvPolynomial.aeval P g).coeff s = 0
      by_cases hs : ∀ i : σ, s i < B
      · let k : σ → Fin B := fun i => ⟨s i, hs i⟩
        have hks : (Finsupp.equivFunOnFinite.symm fun i => (k i).val) = s := by
          ext i; rfl
        have hLk : L c k = 0 := congrFun hcL k
        simpa [L, g, hks] using hLk
      · push Not at hs
        obtain ⟨i₀, hi₀⟩ := hs
        by_contra hne0
        have hmem : s ∈ (MvPolynomial.aeval P g).support :=
          MvPolynomial.mem_support_iff.mpr hne0
        have hle_deg : s.sum (fun _ n => n) ≤ (MvPolynomial.aeval P g).totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hi₀_le : s i₀ ≤ s.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        omega
    intro x
    have hcomp : MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g =
        MvPolynomial.aeval x (MvPolynomial.aeval P g) := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hfg, map_zero]

/-! ## Part 2: Chart Covering of Rank-`≤ r` Tensors & Dense Open Lower Bound -/

private lemma cprankMax1_eq_outer {m₁ m₂ m₃ : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin m₁ → ℂ) (b : Fin m₂ → ℂ) (c : Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = a i * b j * c k := by
  cases h with
  | cons a₁ b₁ hb₁ =>
    cases hb₁ with
    | cons a₂ b₂ hb₂ =>
      cases hb₂ with
      | cons a₃ b₃ hb₃ =>
        cases hb₃ with
        | nil =>
          refine ⟨fun i => a₁ ⟨[i.val], by simp [i.isLt]⟩,
            fun j => a₂ ⟨[j.val], by simp [j.isLt]⟩,
            fun k => a₃ ⟨[k.val], by simp [k.isLt]⟩ * b₃ ⟨[], by simp⟩,
            fun i j k => ?_⟩
          simp [mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
          ring

private lemma cprankMax_mono {m₁ m₂ m₃ n m : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (hnm : n ≤ m) (h : Holor.CPRankMax n T) : Holor.CPRankMax m T := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rwa [hn] at h
  | succ m ih =>
    by_cases hle : n ≤ m
    · have h0 : Holor.CPRankMax1 (0 : Holor ℂ [m₁, m₂, m₃]) := by
        have hz : (0 : Holor ℂ [m₁, m₂, m₃]) =
            Holor.mul (fun _ : HolorIndex [m₁] => (0 : ℂ))
              (Holor.mul (fun _ : HolorIndex [m₂] => (0 : ℂ))
                (Holor.mul (fun _ : HolorIndex [m₃] => (0 : ℂ))
                  (fun _ : HolorIndex [] => (0 : ℂ)))) := by
          funext idx; simp [Holor.mul]; rfl
        rw [hz]
        exact Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
          (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
      have hadd : (0 : Holor ℂ [m₁, m₂, m₃]) + T = T := zero_add T
      rw [← hadd]
      exact Holor.CPRankMax.succ m 0 T h0 (ih hle)
    · have heq : n = m + 1 := by omega
      rwa [heq] at h

private lemma cprankMax_eq_sum_outer {m₁ m₂ m₃ r : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax r T) :
    ∃ (a : Fin r → Fin m₁ → ℂ) (b : Fin r → Fin m₂ → ℂ) (c : Fin r → Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = ∑ t : Fin r, a t i * b t j * c t k := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i j k => by rfl⟩
  | succ r ih =>
    cases h with
    | succ =>
      rename_i x y hx hy
      obtain ⟨ax, bx, cx, hxe⟩ := cprankMax1_eq_outer hx
      obtain ⟨ay, by_, cy, hye⟩ := ih hy
      refine ⟨Fin.cons ax ay, Fin.cons bx by_, Fin.cons cx cy, fun i j k => ?_⟩
      change x (mkIdx3 i j k) + y (mkIdx3 i j k) = _
      rw [hxe, hye, Fin.sum_univ_succ]
      rfl

private abbrev ChartParam (m₁ m₂ m₃ r : ℕ) (ch : Fin r → Fin m₁ × Fin m₂) : Type :=
  (Σ t : Fin r, {i : Fin m₁ // i ≠ (ch t).1}) ⊕
  (Σ t : Fin r, {j : Fin m₂ // j ≠ (ch t).2}) ⊕
  (Fin r × Fin m₃)

private noncomputable def chartPoly {m₁ m₂ m₃ r : ℕ} (ch : Fin r → Fin m₁ × Fin m₂) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ChartParam m₁ m₂ m₃ r ch) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      (if hi : i = (ch t).1 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inl ⟨t, ⟨i, hi⟩⟩)) *
      (if hj : j = (ch t).2 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private lemma chartParam_card {m₁ m₂ m₃ r : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ch : Fin r → Fin m₁ × Fin m₂) :
    Fintype.card (ChartParam m₁ m₂ m₃ r ch) = r * (m₁ - 1 + (m₂ - 1) + m₃) := by
  have h1 : ∀ t : Fin r, Fintype.card {i : Fin m₁ // i ≠ (ch t).1} = m₁ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).1)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  have h2 : ∀ t : Fin r, Fintype.card {j : Fin m₂ // j ≠ (ch t).2} = m₂ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).2)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  simp only [ChartParam, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, h1, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma dense_open_cprank_gt_of_dim_lt {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdim : r * (m₁ - 1 + (m₂ - 1) + m₃) < m₁ * m₂ * m₃) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, r + 1 ≤ T.cprank := by
  classical
  have hchart_poly : ∀ ch : Fin r → Fin m₁ × Fin m₂,
      ∃ g : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ, g ≠ 0 ∧
        ∀ x : ChartParam m₁ m₂ m₃ r ch → ℂ,
          MvPolynomial.aeval (fun idx => MvPolynomial.aeval x (chartPoly ch idx)) g = 0 := by
    intro ch
    apply exists_nonzero_poly_vanishing_on_range_of_card_lt
    rw [chartParam_card hm₁ hm₂ ch]
    simpa [TensorIdx, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hdim
  choose g hg_ne hg_van using hchart_poly
  let g_all : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ := ∏ ch : Fin r → Fin m₁ × Fin m₂, g ch
  have hg_all_ne : g_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ch _ => hg_ne ch
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg_all_ne
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g_all ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  by_contra hlt
  push Not at hlt
  have hle : (e y).cprank ≤ r := by omega
  have hspec : Holor.CPRankMax (e y).cprank (e y) :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n (e y))
      ⟨[m₁, m₂, m₃].prod, Holor.cprankMax_upper_bound (e y)⟩
  have hmax : Holor.CPRankMax r (e y) := cprankMax_mono hle hspec
  obtain ⟨a, b, c, habc⟩ := cprankMax_eq_sum_outer hmax
  -- Choose normalized chart `ch` and parameter `x` realizing `y`
  let ch : Fin r → Fin m₁ × Fin m₂ := fun t =>
    if h : (∃ i : Fin m₁, a t i ≠ 0) ∧ (∃ j : Fin m₂, b t j ≠ 0) then
      (Classical.choose h.1, Classical.choose h.2)
    else
      (⟨0, hm₁⟩, ⟨0, hm₂⟩)
  let x : ChartParam m₁ m₂ m₃ r ch → ℂ := fun
    | Sum.inl ⟨t, ⟨i, _⟩⟩ =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (a t (Classical.choose h.1))⁻¹ * a t i
      else 0
    | Sum.inr (Sum.inl ⟨t, ⟨j, _⟩⟩) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (b t (Classical.choose h.2))⁻¹ * b t j
      else 0
    | Sum.inr (Sum.inr (t, k)) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k
      else 0
  have hy_eq : y = fun idx => MvPolynomial.aeval x (chartPoly ch idx) := by
    ext ⟨i, j, k⟩
    have h1 : y (i, j, k) = (e y) (mkIdx3 i j k) :=
      (congrArg y ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))).symm
    rw [h1, habc i j k]
    simp only [chartPoly, map_sum, map_mul, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0)
    · have ha0 : a t (Classical.choose h.1) ≠ 0 := Classical.choose_spec h.1
      have hb0 : b t (Classical.choose h.2) ≠ 0 := Classical.choose_spec h.2
      have hch1 : (ch t).1 = Classical.choose h.1 := by simp [ch, h]
      have hch2 : (ch t).2 = Classical.choose h.2 := by simp [ch, h]
      have hx_c : x (Sum.inr (Sum.inr (t, k))) =
          a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k := dite_eq_left h
      by_cases hi : i = (ch t).1 <;> by_cases hj : j = (ch t).2
      · simp only [hi, hj, ↓reduceDIte, map_one, one_mul, hx_c]
        rw [hch1, hch2]
      · have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, one_mul, MvPolynomial.aeval_X, hx_b, hx_c]
        rw [hch1]
        field_simp [hb0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, mul_one, MvPolynomial.aeval_X, hx_a, hx_c]
        rw [hch2]
        field_simp [ha0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, MvPolynomial.aeval_X, hx_a, hx_b, hx_c]
        field_simp [ha0, hb0]
    · have hab0 : a t i * b t j * c t k = 0 := by
        by_contra hne
        exact h ⟨⟨i, fun ha => hne (by simp [ha])⟩, ⟨j, fun hb => hne (by simp [hb])⟩⟩
      have hx_c : x (Sum.inr (Sum.inr (t, k))) = 0 := dite_eq_right h
      rw [hab0, hx_c, mul_zero]
  have hvan_all : MvPolynomial.aeval y g_all = 0 := by
    simp only [g_all, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ch) (by rw [hy_eq]; exact hg_van ch x)
  exact hyU hvan_all

/-! ## Part 3: Dominant Polynomial Map Engine (Chevalley + Nullstellensatz + IFT) -/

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
  have hf_fp : f.toRingHom.FinitePresentation := by
    let : Algebra (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) := f.toRingHom.toAlgebra
    change (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    have hft : Algebra.FiniteType (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)
    exact Algebra.FinitePresentation.of_finiteType.mp hft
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
  obtain ⟨g, hg0, hg_sub⟩ :=
    (exists_basicOpen_subset_of_isConstructible_of_bot_mem hcons).1 hbot_mem
  refine ⟨g, hg0, fun y hy => ?_⟩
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

/-! ## Part 4: Surjective Jacobian for Rank-`r` Parameterization (`r > (m₁ - 1)(m₂ - 1)`, `r ≥ m₃`) -/

private lemma poly_eval_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

private lemma bivariate_vanishing_lemma {m₁ m₂ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hcrit : (m₁ - 1) * (m₂ - 1) < r)
    (s : Fin r) (M : Fin m₁ → Fin m₂ → ℂ)
    (hcol : ∀ i : Fin m₁, ∑ j : Fin m₂, M i j * ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0)
    (hrow : ∀ j : Fin m₂, ∑ i : Fin m₁, M i j * (s.val + 1 : ℂ) ^ i.val = 0)
    (hpt : ∀ t : Fin r, ∑ i : Fin m₁, ∑ j : Fin m₂,
      M i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0) :
    ∀ i j, M i j = 0 := by
  let x : Fin r → ℂ := fun t => (t.val + 1 : ℂ)
  let y : Fin r → ℂ := fun t => (x t) ^ (m₁ - 1)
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
  have hr_uni_eval : ∀ t : Fin r, t ≠ s → r_uni.eval (x t) = 0 := by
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
      have hnat : (t.val + 1 : ℕ) = (s.val + 1 : ℕ) := by exact_mod_cast heq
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
    have hS_card : S.card = r - 1 := by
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

private abbrev ParamIdx (m₁ m₂ m₃ r : ℕ) : Type :=
  (Fin r × Fin m₁) ⊕ (Fin r × Fin m₂) ⊕ (Fin r × Fin m₃)

private noncomputable def rankParamPoly (m₁ m₂ m₃ r : ℕ) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ParamIdx m₁ m₂ m₃ r) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      MvPolynomial.X (Sum.inl (t, i)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, j))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private noncomputable def rankParamMap (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) → (TensorIdx m₁ m₂ m₃ → ℂ) :=
  fun p idx => MvPolynomial.aeval p (rankParamPoly m₁ m₂ m₃ r idx)

private lemma rankParamMap_eval {m₁ m₂ m₃ r : ℕ} (p : ParamIdx m₁ m₂ m₃ r → ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    rankParamMap m₁ m₂ m₃ r p (i, j, k) = ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) := by
  simp [rankParamMap, rankParamPoly]

private lemma rankParamMap_contDiff (m₁ m₂ m₃ r : ℕ) :
    ContDiff ℂ 1 (rankParamMap m₁ m₂ m₃ r) := by
  rw [contDiff_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  refine ContDiff.sum fun t _ => ?_
  exact ((contDiff_apply ℂ (fun _ => ℂ) (Sum.inl (t, i))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inl (t, j))))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inr (t, k))))

private def rankParamBase (m₁ m₂ m₃ r : ℕ) : ParamIdx m₁ m₂ m₃ r → ℂ := fun
  | Sum.inl (t, i) => (t.val + 1 : ℂ) ^ i.val
  | Sum.inr (Sum.inl (t, j)) => ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val
  | Sum.inr (Sum.inr (t, k)) => if t.val = k.val then 1 else 0

private noncomputable def rankParamDerivLin (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
    let p₀ := rankParamBase m₁ m₂ m₃ r
    let ⟨i, j, k⟩ := idx
    ∑ t : Fin r,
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

private noncomputable def rankParamDeriv (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin m₁ m₂ m₃ r).toContinuousLinearMap

private lemma rankParam_hasFDerivAt (m₁ m₂ m₃ r : ℕ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃ r) (rankParamDeriv m₁ m₂ m₃ r) (rankParamBase m₁ m₂ m₃ r) := by
  let p₀ := rankParamBase m₁ m₂ m₃ r
  let D := rankParamDeriv m₁ m₂ m₃ r
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv m₁ m₂ m₃ r = D from rfl, hDeq, hasFDerivAt_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  let Lterm : Fin r → ((ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] ℂ) := fun t =>
    (p₀ (Sum.inr (Sum.inr (t, k))) •
      (p₀ (Sum.inr (Sum.inl (t, j))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)) +
       p₀ (Sum.inl (t, i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))))) +
    (p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j)))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))
  have hterm : ∀ t : Fin r,
      HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ =>
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
        (Lterm t) p₀ := by
    intro t
    have ha : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i)))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))).hasFDerivAt
    have hb : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))).hasFDerivAt
    have hc : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inr (t, k))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))).hasFDerivAt
    have habc := (ha.mul hb).mul hc
    have hL : Lterm t =
        (((fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i))) *
          (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))) p₀ •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k))) +
          p₀ (Sum.inr (Sum.inr (t, k))) •
            (p₀ (Sum.inl (t, i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))) +
            p₀ (Sum.inr (Sum.inl (t, j))) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
      ring
    rw [hL]
    exact habc
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin r))) (fun t _ => hterm t)
  have hLeq : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin r, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sum_apply,
      Lterm, add_apply, smul_apply, smul_eq_mul]
    change ∑ t : Fin r,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k)))) = _
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLeq]
  exact hsum

private lemma rankParamDeriv_surjective {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hm₃r : m₃ ≤ r) (hcrit : (m₁ - 1) * (m₂ - 1) < r) :
    Function.Surjective (rankParamDeriv m₁ m₂ m₃ r) := by
  let D := rankParamDeriv m₁ m₂ m₃ r
  let p₀ := rankParamBase m₁ m₂ m₃ r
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
  have hprojW_D : ∀ v : ParamIdx m₁ m₂ m₃ r → ℂ, projW (D v) = 0 := fun v =>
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
  have hφ_D : ∀ v : ParamIdx m₁ m₂ m₃ r → ℂ, φ (D v) = 0 := fun v => by simp [φ, hprojW_D v]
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
    let s' : Fin r := Fin.castLE hm₃r s
    have hcol : ∀ i : Fin m₁,
        ∑ j : Fin m₂, M s i j * ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro i
      have h0 := hφ_D (Pi.single (Sum.inl (s', i)) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i' j k, D (Pi.single (Sum.inl (s', i)) 1) (i', j, k) =
          if i' = i ∧ k = s then ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i' j k
        change ∑ t : Fin r,
          ((Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t, i')) *
            p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) *
            (Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t, j))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) * p₀ (Sum.inr (Sum.inl (t, j))) *
            (Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s']
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, Sum.inl.injEq, Prod.mk.injEq, true_and]
          by_cases hi : i' = i <;> by_cases hk : k = s <;>
            simp [hi, hk, s']
          intro h; exact absurd (Fin.ext h.symm) hk
        · intro t _ hts
          have h1 : (Sum.inl (t, i') : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inl (s', i) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h1]
        · intro h; exact absurd (Finset.mem_univ s') h
      have hcalc : ∑ i' : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃,
          M k i' j * D (Pi.single (Sum.inl (s', i)) 1) (i', j, k) =
          ∑ j : Fin m₂, M s i j * ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val := by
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
        ∑ i : Fin m₁, M s i j * (s'.val + 1 : ℂ) ^ i.val = 0 := by
      intro j
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inl (s', j))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j' k, D (Pi.single (Sum.inr (Sum.inl (s', j))) 1) (i, j', k) =
          if j' = j ∧ k = s then (s'.val + 1 : ℂ) ^ i.val else 0 := by
        intro i j' k
        change ∑ t : Fin r,
          ((Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t, i)) *
            p₀ (Sum.inr (Sum.inl (t, j'))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) *
            (Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t, j'))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j'))) *
            (Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s']
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, zero_add, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, true_and]
          by_cases hj : j' = j <;> by_cases hk : k = s <;>
            simp [hj, hk, s']
          intro h; exact absurd (Fin.ext h.symm) hk
        · intro t _ hts
          have h2 : (Sum.inr (Sum.inl (t, j')) : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inr (Sum.inl (s', j)) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h2]
        · intro h; exact absurd (Finset.mem_univ s') h
      have hcalc : ∑ i : Fin m₁, ∑ j' : Fin m₂, ∑ k : Fin m₃,
          M k i j' * D (Pi.single (Sum.inr (Sum.inl (s', j))) 1) (i, j', k) =
          ∑ i : Fin m₁, M s i j * (s'.val + 1 : ℂ) ^ i.val := by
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
    have hpt : ∀ t : Fin r, ∑ i : Fin m₁, ∑ j : Fin m₂,
        M s i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro t
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inr (t, s))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j k, D (Pi.single (Sum.inr (Sum.inr (t, s))) 1) (i, j, k) =
          if k = s then (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i j k
        change ∑ t' : Fin r,
          ((Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t', i)) *
            p₀ (Sum.inr (Sum.inl (t', j))) * p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t', j))) *
            p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) * p₀ (Sum.inr (Sum.inl (t', j))) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t', k)))) = _
        rw [Finset.sum_eq_single t]
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, zero_add, Sum.inr.injEq, Prod.mk.injEq, true_and]
          by_cases hk : k = s <;> simp [hk]
        · intro t' _ ht'
          have h3 : (Sum.inr (Sum.inr (t', k)) : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inr (Sum.inr (t, s)) := fun h => by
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
    exact bivariate_vanishing_lemma hm₁ hm₂ hcrit s' (M s) hcol hrow hpt
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => by rw [hM_zero k i j, zero_mul]

private lemma dense_open_cprank_le_of_gt_critical {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hm₃r : m₃ ≤ r) (hcrit : (m₁ - 1) * (m₂ - 1) < r) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  have hsurj : Function.Surjective
      (fderiv ℂ (rankParamMap m₁ m₂ m₃ r) (rankParamBase m₁ m₂ m₃ r)) := by
    rw [(rankParam_hasFDerivAt m₁ m₂ m₃ r).fderiv]
    exact rankParamDeriv_surjective hm₁ hm₂ hm₃r hcrit
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    exists_nonempty_open_subset_range_of_surjective_fderiv (rankParamMap_contDiff m₁ m₂ m₃ r) hsurj
  obtain ⟨g, hg0, hg_sub⟩ :=
    exists_nonzero_poly_subset_range (rankParamPoly m₁ m₂ m₃ r) hVopen hVne hVsub
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg0
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  obtain ⟨p, hp⟩ := hg_sub y hyU
  let term : Fin r → Holor ℂ [m₁, m₂, m₃] := fun t =>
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
  have hterm_r1 : ∀ t : Fin r, Holor.CPRankMax1 (term t) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : e y = ∑ t : Fin r, term t := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ t : Fin r, term t) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ t : Fin r, term t (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply]
    have hy_eq : e y (idx3Equiv m₁ m₂ m₃ (i, j, k)) = rankParamMap m₁ m₂ m₃ r p (i, j, k) := by
      rw [← hp]
      exact congrArg (rankParamMap m₁ m₂ m₃ r p) ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))
    rw [hy_eq, rankParamMap_eval, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    ring
  have hmax : ∀ S : Finset (Fin r), Holor.CPRankMax S.card (∑ t ∈ S, term t) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht]
      exact Holor.CPRankMax.succ S.card (term t) (∑ x ∈ S, term x) (hterm_r1 t) ih
  have hspec : Holor.CPRankMax r (e y) := by
    rw [hsum]
    simpa [Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec

end Helpers

/-- The generic rank at the critical boundary is $(m_1-1)(m_2-1)+1$
[Fri12, Corollary 6.4(2)]. By `critical_ceilDiv`, this is the dimension-count value in
`isGenericRank_of_le_critical`. -/
theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  set m₃ := (m₁ - 1) * (m₂ - 1)
  have hm₃_pos : 0 < m₃ := Nat.mul_pos (by omega) (by omega)
  have hdim : m₃ * (m₁ - 1 + (m₂ - 1) + m₃) < m₁ * m₂ * m₃ := by
    have hsum : m₁ - 1 + (m₂ - 1) + m₃ < m₁ * m₂ := by
      have ha : m₁ - 1 + 1 = m₁ := by omega
      have hb : m₂ - 1 + 1 = m₂ := by omega
      have hmul : (m₁ - 1) * (m₂ - 1) + (m₁ - 1) + (m₂ - 1) + 1 = m₁ * m₂ := by
        zify [show 1 ≤ m₁ by omega, show 1 ≤ m₂ by omega]
        ring
      dsimp [m₃]
      omega
    calc m₃ * (m₁ - 1 + (m₂ - 1) + m₃)
        < m₃ * (m₁ * m₂) := Nat.mul_lt_mul_of_pos_left hsum hm₃_pos
      _ = m₁ * m₂ * m₃ := by ring
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r := m₃)
      (by omega) (by omega) hdim
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_gt_critical (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r := m₃ + 1)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
  exact le_antisymm (hU₂_le T hT.2) (hU₁_ge T hT.1)

end Arxiv.«0805.3777»
