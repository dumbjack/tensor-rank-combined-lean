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

/-! ## Part 4: Generic Rank-`r` Parameterization & Surjective-Jacobian Upper Bound -/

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

private noncomputable def rankParamDerivLin {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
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

private noncomputable def rankParamDeriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin p₀).toContinuousLinearMap

private lemma rankParam_hasFDerivAt {m₁ m₂ m₃ r : ℕ} (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃ r) (rankParamDeriv p₀) p₀ := by
  let D := rankParamDeriv p₀
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv p₀ = D from rfl, hDeq, hasFDerivAt_pi]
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
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
        smul_eq_mul]
      ring
    rw [hL]
    exact habc
  have hsum : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
      (∑ t : Fin r, Lterm t) p₀ :=
    HasFDerivAt.fun_sum fun t _ => hterm t
  have hLsum : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin r, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [D, rankParamDeriv, rankParamDerivLin, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, sum_apply, Lterm, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLsum]
  exact hsum

private lemma dense_open_cprank_le_of_surjective_deriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ)
    (hsurj_D : Function.Surjective (rankParamDeriv p₀)) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  have hsurj : Function.Surjective (fderiv ℂ (rankParamMap m₁ m₂ m₃ r) p₀) := by
    rw [(rankParam_hasFDerivAt p₀).fderiv]
    exact hsurj_D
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

/-! ## Part 5: Explicit Block-Decomposed Base Point for `3 × 2p × 2p` at Rank `3p` -/

private def aVec (x : ℂ) : Fin 3 → Fin 3 → ℂ
  | 0, 0 => 1
  | 0, 1 => x
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => x
  | 2, 0 => x
  | 2, 1 => 0
  | 2, 2 => 1

private def bcVec : Fin 3 → Fin 2 → ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 1

/-- Explicit base point for `3 × 2p × 2p` at rank `r = 3p`:
block `q ∈ Fin p` carries 3 rank-1 terms (`m ∈ Fin 3`) with slice weights
`aVec q m` and `2 × 2` block factors `bcVec m` supported in block `q`. -/
private def threeEvenBase (p : ℕ) : ParamIdx 3 (2 * p) (2 * p) (3 * p) → ℂ := fun
  | Sum.inl (t, k) => aVec ((t.val / 3 : ℕ) : ℂ) ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ k
  | Sum.inr (Sum.inl (t, j)) =>
      if j.val / 2 = t.val / 3 then bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
        ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
      else 0
  | Sum.inr (Sum.inr (t, l)) =>
      if l.val / 2 = t.val / 3 then bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
        ⟨l.val % 2, Nat.mod_lt _ (by omega)⟩
      else 0

/-- Diagonal `2 × 2` block vanishing: if `w : Fin 3 → Fin 2 → Fin 2 → ℂ` satisfies the
tangent-space orthogonality equations for block `x : ℕ`, then `w = 0`. -/
private lemma diag_block_zero (x : ℕ) (w : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hpt : ∀ (m k : Fin 3), ∑ i : Fin 2, ∑ j : Fin 2,
      w k i j * bcVec m i * bcVec m j = 0)
    (hrow : ∀ (m : Fin 3) (j : Fin 2), ∑ k : Fin 3, ∑ i : Fin 2,
      w k i j * aVec (x : ℂ) m k * bcVec m i = 0) :
    ∀ k i j, w k i j = 0 := by
  have h00 : ∀ k : Fin 3, w k 0 0 = 0 := by
    intro k
    have h := hpt 0 k
    simp [Fin.sum_univ_two, bcVec] at h
    exact h
  have h11 : ∀ k : Fin 3, w k 1 1 = 0 := by
    intro k
    have h := hpt 1 k
    simp [Fin.sum_univ_two, bcVec] at h
    exact h
  have hanti : ∀ k : Fin 3, w k 1 0 = -w k 0 1 := by
    intro k
    have h := hpt 2 k
    simp [Fin.sum_univ_two, bcVec, h00 k, h11 k] at h
    linear_combination h
  have hr01 : w 0 0 1 + (x : ℂ) * w 1 0 1 = 0 := by
    have h := hrow 0 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr10 : w 1 1 0 + (x : ℂ) * w 2 1 0 = 0 := by
    have h := hrow 1 0
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr21 : (x : ℂ) * (w 0 0 1 + w 0 1 1) + (w 2 0 1 + w 2 1 1) = 0 := by
    have h := hrow 2 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hpoly : ((x : ℂ) ^ 3 + 1) * w 2 0 1 = 0 := by
    linear_combination -(x : ℂ) * hr01 - (x : ℂ) ^ 2 * hr10 + hr21
      + (x : ℂ) ^ 2 * hanti 1 + (x : ℂ) ^ 3 * hanti 2 - (x : ℂ) * h11 0 - h11 2
  have hne : ((x : ℂ) ^ 3 + 1) ≠ 0 := by
    have hnat : x ^ 3 + 1 ≠ 0 := by positivity
    exact_mod_cast hnat
  have hw201 : w 2 0 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hne
  have hw101 : w 1 0 1 = 0 := by
    linear_combination -hr10 + hanti 1 + (x : ℂ) * hanti 2 - (x : ℂ) * hw201
  have hw001 : w 0 0 1 = 0 := by linear_combination hr01 - (x : ℂ) * hw101
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp
  · exact h00 0
  · exact hw001
  · rw [hanti 0, hw001, neg_zero]
  · exact h11 0
  · exact h00 1
  · exact hw101
  · rw [hanti 1, hw101, neg_zero]
  · exact h11 1
  · exact h00 2
  · exact hw201
  · rw [hanti 2, hw201, neg_zero]
  · exact h11 2

/-- Off-diagonal `2 × 2` block vanishing: for distinct blocks `x ≠ y`, the 6 row equations
from block `x` and 6 column equations from block `y` force all 12 entries of `w` to vanish. -/
private lemma offdiag_block_zero (x y : ℕ) (hxy : x ≠ y) (w : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hrow : ∀ (m : Fin 3) (j : Fin 2), ∑ k : Fin 3, ∑ i : Fin 2,
      w k i j * aVec (x : ℂ) m k * bcVec m i = 0)
    (hcol : ∀ (m : Fin 3) (i : Fin 2), ∑ k : Fin 3, ∑ j : Fin 2,
      w k i j * aVec (y : ℂ) m k * bcVec m j = 0) :
    ∀ k i j, w k i j = 0 := by
  have hr00 : w 0 0 0 + (x : ℂ) * w 1 0 0 = 0 := by
    have h := hrow 0 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr01 : w 0 0 1 + (x : ℂ) * w 1 0 1 = 0 := by
    have h := hrow 0 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr10 : w 1 1 0 + (x : ℂ) * w 2 1 0 = 0 := by
    have h := hrow 1 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr11 : w 1 1 1 + (x : ℂ) * w 2 1 1 = 0 := by
    have h := hrow 1 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr20 : (x : ℂ) * (w 0 0 0 + w 0 1 0) + (w 2 0 0 + w 2 1 0) = 0 := by
    have h := hrow 2 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr21 : (x : ℂ) * (w 0 0 1 + w 0 1 1) + (w 2 0 1 + w 2 1 1) = 0 := by
    have h := hrow 2 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc00 : w 0 0 0 + (y : ℂ) * w 1 0 0 = 0 := by
    have h := hcol 0 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc01 : w 0 1 0 + (y : ℂ) * w 1 1 0 = 0 := by
    have h := hcol 0 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc10 : w 1 0 1 + (y : ℂ) * w 2 0 1 = 0 := by
    have h := hcol 1 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc11 : w 1 1 1 + (y : ℂ) * w 2 1 1 = 0 := by
    have h := hcol 1 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc20 : (y : ℂ) * (w 0 0 0 + w 0 0 1) + (w 2 0 0 + w 2 0 1) = 0 := by
    have h := hcol 2 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc21 : (y : ℂ) * (w 0 1 0 + w 0 1 1) + (w 2 1 0 + w 2 1 1) = 0 := by
    have h := hcol 2 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hxyC : (x : ℂ) - (y : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact Nat.cast_injective.ne hxy
  have hxy3C : (x : ℂ) ^ 3 * (y : ℂ) ^ 3 - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hnat : x ^ 3 * y ^ 3 = 1 := by
      have hcast : ((x ^ 3 * y ^ 3 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using heq
      exact Nat.cast_injective hcast
    have hx3 : x ^ 3 = 1 := (mul_eq_one.mp hnat).1
    have hy3 : y ^ 3 = 1 := (mul_eq_one.mp hnat).2
    have hx1 : x = 1 := by
      have : x ^ 3 = 1 ^ 3 := by simpa using hx3
      exact Nat.pow_left_injective (by omega) this
    have hy1 : y = 1 := by
      have : y ^ 3 = 1 ^ 3 := by simpa using hy3
      exact Nat.pow_left_injective (by omega) this
    exact hxy (hx1.trans hy1.symm)
  have hw100 : w 1 0 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination hr00 - hc00 : ((x : ℂ) - y) * w 1 0 0 = 0)).resolve_left hxyC
  have hw000 : w 0 0 0 = 0 := by linear_combination hr00 - (x : ℂ) * hw100
  have hw211 : w 2 1 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hr11 - hc11 : ((x : ℂ) - y) * w 2 1 1 = 0)).resolve_left hxyC
  have hw111 : w 1 1 1 = 0 := by linear_combination hr11 - (x : ℂ) * hw211
  -- Eliminate w200 between hr20 and hc20, and w011 between hr21 and hc21
  have hrel1 : ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 0 1 - ((x : ℂ) ^ 2 * y + 1) * w 2 1 0 = 0 := by
    linear_combination hc20 - hr20 - (y : ℂ) * hr01 + (x : ℂ) * (y : ℂ) * hc10
      + (x : ℂ) * hc01 - (x : ℂ) * (y : ℂ) * hr10 + ((x : ℂ) - y) * hw000
  have hrel2 : (y : ℂ) * ((x : ℂ) ^ 2 * y + 1) * w 2 0 1 -
      (x : ℂ) * ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 1 0 = 0 := by
    linear_combination (y : ℂ) * hr21 - (x : ℂ) * hc21 - (x : ℂ) * (y : ℂ) * hr01
      + (x : ℂ) ^ 2 * (y : ℂ) * hc10 + (x : ℂ) * (y : ℂ) * hc01
      - (x : ℂ) * (y : ℂ) ^ 2 * hr10 + ((x : ℂ) - y) * hw211
  have hdet : ((x : ℂ) - y) * ((x : ℂ) ^ 3 * (y : ℂ) ^ 3 - 1) * w 2 1 0 = 0 := by
    linear_combination -(y : ℂ) * ((x : ℂ) ^ 2 * y + 1) * hrel1
      + ((x : ℂ) * (y : ℂ) ^ 2 + 1) * hrel2
  have hw210 : w 2 1 0 = 0 :=
    (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hxyC hxy3C)
  have hpos : ((x : ℂ) * (y : ℂ) ^ 2 + 1) ≠ 0 := by
    have hnat : x * y ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast hnat
  have hw201 : w 2 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hrel1 + ((x : ℂ) ^ 2 * y + 1) * hw210 :
      ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 0 1 = 0)).resolve_left hpos
  have hw101 : w 1 0 1 = 0 := by linear_combination hc10 - (y : ℂ) * hw201
  have hw001 : w 0 0 1 = 0 := by linear_combination hr01 - (x : ℂ) * hw101
  have hw110 : w 1 1 0 = 0 := by linear_combination hr10 - (x : ℂ) * hw210
  have hw010 : w 0 1 0 = 0 := by linear_combination hc01 - (y : ℂ) * hw110
  have hw200 : w 2 0 0 = 0 := by
    linear_combination hr20 - (x : ℂ) * hw000 - (x : ℂ) * hw010 - hw210
  have hw011 : w 0 1 1 = 0 := by
    have hmul : ((x : ℂ) - y) * w 0 1 1 = 0 := by
      linear_combination hr21 - hc21 - (x : ℂ) * hw001 + (y : ℂ) * hw010
        - hw201 + hw210
    exact (mul_eq_zero.mp hmul).resolve_left hxyC
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j
  · exact hw000
  · exact hw001
  · exact hw010
  · exact hw011
  · exact hw100
  · exact hw101
  · exact hw110
  · exact hw111
  · exact hw200
  · exact hw201
  · exact hw210
  · exact hw211

private lemma rankParamDeriv_threeEven_surjective (p : ℕ) :
    Function.Surjective (rankParamDeriv (threeEvenBase p)) := by
  let p₀ := threeEvenBase p
  let D := rankParamDeriv p₀
  let L := rankParamDerivLin p₀
  have hD_eq : (D : (ParamIdx 3 (2 * p) (2 * p) (3 * p) → ℂ) → (TensorIdx 3 (2 * p) (2 * p) → ℂ)) = L :=
    rfl
  rw [hD_eq, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hK
    exact hne (by simpa using hK.sup_eq_top)
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  let projK : (TensorIdx 3 (2 * p) (2 * p) → ℂ) →ₗ[ℂ] K :=
    Submodule.projectionOnto K (LinearMap.range L) hK.symm
  have hprojK_L : ∀ v, projK (L v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hK.symm ⟨L v, ⟨v, rfl⟩⟩
  have hprojK_w : projK w = ⟨w, hwK⟩ :=
    Submodule.projectionOnto_apply_left hK.symm ⟨w, hwK⟩
  have hne_pair : (⟨w, hwK⟩ : K) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace ℂ K
  have hex_coord : ∃ idx, B.repr ⟨w, hwK⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_pair (B.repr.injective (by ext idx; simp [hall idx]))
  obtain ⟨bidx, hbidx⟩ := hex_coord
  let ψ : K →ₗ[ℂ] ℂ := B.coord bidx
  have hψ : ψ ⟨w, hwK⟩ ≠ 0 := hbidx
  let φ : (TensorIdx 3 (2 * p) (2 * p) → ℂ) →ₗ[ℂ] ℂ := ψ.comp projK
  have hφ_w : φ w ≠ 0 := by simpa [φ, hprojK_w] using hψ
  have hφ_range : ∀ v, φ (L v) = 0 := fun v => by simp [φ, hprojK_L v]
  let W : Fin 3 → Fin (2 * p) → Fin (2 * p) → ℂ := fun k j l =>
    φ (Pi.single (k, j, l) 1)
  have hφ_expand : ∀ z : TensorIdx 3 (2 * p) (2 * p) → ℂ,
      φ z = ∑ k : Fin 3, ∑ j : Fin (2 * p), ∑ l : Fin (2 * p), W k j l * z (k, j, l) := by
    intro z
    have hz : z = ∑ idx : TensorIdx 3 (2 * p) (2 * p), z idx • Pi.single idx (1 : ℂ) := by
      ext idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ idx) h
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  -- Helper index constructors for block `q : Fin p`
  let mkT : Fin p → Fin 3 → Fin (3 * p) := fun q m =>
    ⟨3 * q.val + m.val, by omega⟩
  let mkB : Fin p → Fin 2 → Fin (2 * p) := fun q i =>
    ⟨2 * q.val + i.val, by omega⟩
  have hT_div : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val / 3 = q.val := by
    intro q m; dsimp [mkT]; omega
  have hT_mod : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val % 3 = m.val := by
    intro q m; dsimp [mkT]; omega
  have hB_div : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val / 2 = q.val := by
    intro q i; dsimp [mkB]; omega
  have hB_mod : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val % 2 = i.val := by
    intro q i; dsimp [mkB]; omega
  -- Evaluate `p₀` at `mkT q m` and `mkB r i`
  have hp₀_a : ∀ (q : Fin p) (m k : Fin 3),
      p₀ (Sum.inl (mkT q m, k)) = aVec (q.val : ℂ) m k := by
    intro q m k
    dsimp [p₀, threeEvenBase]
    rw [hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    rw [hm]
  have hp₀_b : ∀ (q r : Fin p) (m : Fin 3) (i : Fin 2),
      p₀ (Sum.inr (Sum.inl (mkT q m, mkB r i))) = if r = q then bcVec m i else 0 := by
    intro q r m i
    dsimp [p₀, threeEvenBase]
    rw [hB_div r i, hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hi : (⟨(mkB r i).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i :=
      Fin.ext (hB_mod r i)
    rw [hm, hi]
    by_cases hrq : r = q
    · subst hrq; simp
    · have hval : r.val ≠ q.val := fun h => hrq (Fin.ext h)
      simp [hrq, hval]
  have hp₀_c : ∀ (q s : Fin p) (m : Fin 3) (j : Fin 2),
      p₀ (Sum.inr (Sum.inr (mkT q m, mkB s j))) = if s = q then bcVec m j else 0 := by
    intro q s m j
    dsimp [p₀, threeEvenBase]
    rw [hB_div s j, hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hj : (⟨(mkB s j).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j :=
      Fin.ext (hB_mod s j)
    rw [hm, hj]
    by_cases hsq : s = q
    · subst hsq; simp
    · have hval : s.val ≠ q.val := fun h => hsq (Fin.ext h)
      simp [hsq, hval]
  -- Reindexing sums over `Fin (2 * p)` as sums over `Fin p × Fin 2`
  let blockEquiv : Fin p × Fin 2 ≃ Fin (2 * p) :=
    { toFun := fun ⟨q, i⟩ => mkB q i
      invFun := fun j => ⟨⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨q, i⟩ => by ext <;> [exact hB_div q i; exact hB_mod q i]
      right_inv := fun j => Fin.ext (by dsimp [mkB]; omega) }
  -- Extract the 3 families of orthogonality equations on each `2 × 2` block `(r, s)`
  have hpt_eq : ∀ (q : Fin p) (m k : Fin 3),
      ∑ i : Fin 2, ∑ j : Fin 2, W k (mkB q i) (mkB q j) * bcVec m i * bcVec m j = 0 := by
    intro q m k
    have h0 := hφ_range (Pi.single (Sum.inl (mkT q m, k)) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k' : Fin 3) (j l : Fin (2 * p)),
        L (Pi.single (Sum.inl (mkT q m, k)) 1) (k', j, l) =
          if k' = k then
            p₀ (Sum.inr (Sum.inl (mkT q m, j))) * p₀ (Sum.inr (Sum.inr (mkT q m, l)))
          else 0 := by
      intro k' j l
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT q m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
          Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hk : k = k'
        · subst hk; simp
        · have hk' : k' ≠ k := fun h => hk h.symm
          simp [hk']
      · intro t' _ ht'
        have h1 : (Sum.inl (t', k') : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inl (mkT q m, k) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h1]
      · intro h; exact absurd (Finset.mem_univ (mkT q m)) h
    simp_rw [hLval] at h0
    rw [Finset.sum_eq_single k] at h0
    · simp only [↓reduceIte] at h0
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type] at h0
      have h0' : ∑ r : Fin p, ∑ i : Fin 2, ∑ s : Fin p, ∑ j : Fin 2,
          W k (mkB r i) (mkB s j) *
            (p₀ (Sum.inr (Sum.inl (mkT q m, mkB r i))) *
             p₀ (Sum.inr (Sum.inr (mkT q m, mkB s j)))) = 0 := by
        convert h0 using 2 with r
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
        rfl
      rw [Finset.sum_eq_single q] at h0'
      · refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0'
        rw [Finset.sum_eq_single q]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hp₀_b q q m i, hp₀_c q q m j]
          simp [mul_assoc]
        · intro s _ hsq
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hp₀_c q s m j, ite_eq_right hsq, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro r _ hrq
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ =>
          Finset.sum_eq_zero fun j _ => ?_
        rw [hp₀_b q r m i, ite_eq_right hrq, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hrow_eq : ∀ (r s : Fin p) (m : Fin 3) (j : Fin 2),
      ∑ k : Fin 3, ∑ i : Fin 2,
        W k (mkB r i) (mkB s j) * aVec (r.val : ℂ) m k * bcVec m i = 0 := by
    intro r s m j
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inr (mkT r m, mkB s j))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin (2 * p)),
        L (Pi.single (Sum.inr (Sum.inr (mkT r m, mkB s j))) 1) (k, j', l') =
          if l' = mkB s j then
            p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, j')))
          else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT r m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          Sum.inr.injEq, Prod.mk.injEq, true_and]
        by_cases hl : mkB s j = l'
        · subst hl; simp
        · have hl' : l' ≠ mkB s j := fun h => hl h.symm
          simp [hl']
      · intro t' _ ht'
        have h3 : (Sum.inr (Sum.inr (t', l')) : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inr (Sum.inr (mkT r m, mkB s j)) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h3]
      · intro h; exact absurd (Finset.mem_univ (mkT r m)) h
    simp_rw [hLval] at h0
    have h0' : ∑ k : Fin 3, ∑ r' : Fin p, ∑ i : Fin 2,
        W k (mkB r' i) (mkB s j) *
          (p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, mkB r' i)))) = 0 := by
      have hstep : ∑ k : Fin 3, ∑ j' : Fin (2 * p),
          W k j' (mkB s j) *
            (p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, j')))) = 0 := by
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j' _ => ?_).symm.trans h0
        rw [Finset.sum_eq_single (mkB s j)]
        · simp
        · intro l' _ hl'; simp [hl']
        · intro h; exact absurd (Finset.mem_univ (mkB s j)) h
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hstep
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
      rfl
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0'
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp₀_a r m k, hp₀_b r r m i]
      simp [mul_assoc]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hp₀_b r r' m i, ite_eq_right hr', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hcol_eq : ∀ (r s : Fin p) (m : Fin 3) (i : Fin 2),
      ∑ k : Fin 3, ∑ j : Fin 2,
        W k (mkB r i) (mkB s j) * aVec (s.val : ℂ) m k * bcVec m j = 0 := by
    intro r s m i
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inl (mkT s m, mkB r i))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin (2 * p)),
        L (Pi.single (Sum.inr (Sum.inl (mkT s m, mkB r i))) 1) (k, j', l') =
          if j' = mkB r i then
            p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, l')))
          else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT s m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          add_zero, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hj : mkB r i = j'
        · subst hj; simp
        · have hj' : j' ≠ mkB r i := fun h => hj h.symm
          simp [hj']
      · intro t' _ ht'
        have h2 : (Sum.inr (Sum.inl (t', j')) : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inr (Sum.inl (mkT s m, mkB r i)) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h2]
      · intro h; exact absurd (Finset.mem_univ (mkT s m)) h
    simp_rw [hLval] at h0
    have h0' : ∑ k : Fin 3, ∑ s' : Fin p, ∑ j : Fin 2,
        W k (mkB r i) (mkB s' j) *
          (p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, mkB s' j)))) = 0 := by
      have hstep : ∑ k : Fin 3, ∑ l' : Fin (2 * p),
          W k (mkB r i) l' *
            (p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, l')))) = 0 := by
        refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0
        rw [Finset.sum_eq_single (mkB r i)]
        · refine Finset.sum_congr rfl fun l' _ => by simp
        · intro j' _ hj'
          exact Finset.sum_eq_zero fun l' _ => by simp [hj']
        · intro h; exact absurd (Finset.mem_univ (mkB r i)) h
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hstep
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
      rfl
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0'
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp₀_a s m k, hp₀_c s s m j]
      simp [mul_assoc]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hp₀_c s s' m j, ite_eq_right hs', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  -- Conclude `W = 0` block by block
  have hW_zero : ∀ k j l, W k j l = 0 := by
    intro k j l
    obtain ⟨⟨r, i⟩, rfl⟩ := blockEquiv.surjective j
    obtain ⟨⟨s, j'⟩, rfl⟩ := blockEquiv.surjective l
    let wblk : Fin 3 → Fin 2 → Fin 2 → ℂ := fun k' i' j'' => W k' (mkB r i') (mkB s j'')
    by_cases hrs : r = s
    · subst hrs
      exact diag_block_zero r.val wblk (hpt_eq r) (hrow_eq r r) k i j'
    · have hne_val : r.val ≠ s.val := fun h => hrs (Fin.ext h)
      exact offdiag_block_zero r.val s.val hne_val wblk (hrow_eq r s) (hcol_eq r s) k i j'
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun l _ => by rw [hW_zero k j l, zero_mul]

end Helpers

/-- The generic rank of a $3 \times 2p \times 2p$ tensor is $\lceil 12p^2 / (4p + 1) \rceil$, the
value $r_0$ predicted by a dimension count [Fri12, (5.3)]. The hypothesis $2 \leq p$ is the
ordering $3 \leq 2p$ of the format. -/
theorem isGenericRank_three_even {p : ℕ} (hp : 2 ≤ p) :
    IsGenericRank [3, 2 * p, 2 * p] (12 * p ^ 2 ⌈/⌉ (4 * p + 1)) := by
  have hceil : 12 * p ^ 2 ⌈/⌉ (4 * p + 1) = 3 * p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hdiv : 12 * p ^ 2 + (4 * p + 1) - 1 = (4 * p + 1) * (3 * p) + p := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ 4 * p + 1), Nat.add_sub_cancel]
      ring
    rw [hdiv, Nat.mul_add_div (by omega : 0 < 4 * p + 1),
      Nat.div_eq_of_lt (by omega : p < 4 * p + 1), add_zero]
  rw [hceil]
  -- Lower bound: `r = 3p - 1` cannot fill `3 × 2p × 2p`
  have hdim : (3 * p - 1) * (3 - 1 + (2 * p - 1) + 2 * p) < 3 * (2 * p) * (2 * p) := by
    have h1 : 3 - 1 + (2 * p - 1) + 2 * p = 4 * p + 1 := by omega
    rw [h1]
    zify [show 1 ≤ 3 * p by omega]
    nlinarith
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := 3) (m₂ := 2 * p) (m₃ := 2 * p) (r := 3 * p - 1)
      (by omega) (by omega) hdim
  -- Upper bound: explicit block-decomposed base point at `r = 3p` has surjective Jacobian
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_surjective_deriv (threeEvenBase p)
      (rankParamDeriv_threeEven_surjective p)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
  have hge : 3 * p ≤ T.cprank := by
    have := hU₁_ge T hT.1
    omega
  exact le_antisymm (hU₂_le T hT.2) hge

end Arxiv.«0805.3777»
