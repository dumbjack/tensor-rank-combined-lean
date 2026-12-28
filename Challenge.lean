module

public import Mathlib

@[expose] public section

namespace Arxiv.«0805.3777»

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/--
`IsGenericRank ds r` says that `r` is the generic rank of complex tensors of format `ds`: the
tensors of rank `r` contain a dense open set.

This is the form the sources establish: the tensors of rank other than the generic rank lie in a
proper algebraic subset [Fri12, Theorem 3.4]. It determines `r` uniquely, by
`IsGenericRank.unique`.
-/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/--
Above the critical range, a generic tensor of format $(m_1, m_2, m_3)$ has rank
$\min(m_3, m_1m_2)$ [Fri12, (5.1)].
-/
theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ} (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) := by
  sorry

/-- For $u \leq \min(4, m)$ the maximal rank of an $m \times n \times (mn - u)$ tensor is
$mn - \lceil u/2 \rceil$ [BFZ24, (4.24)]. -/
theorem isMaxRank_of_le_min {m n u : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (hu : u ≤ min 4 m) :
    IsMaxRank [m, n, m * n - u] (m * n - u ⌈/⌉ 2) := by
  sorry

/-- Every complex $m \times n \times n$ tensor has rank at most
$\lfloor (m+1)n/2 \rfloor$ for $m,n \geq 3$ [BFZ24, (4.22)]. -/
theorem cprank_le_of_square_slices {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T : Holor ℂ [m, n, n]) : T.cprank ≤ (m + 1) * n / 2 := by
  sorry

/-- The maximal rank of a $3 \times 3 \times 3$ tensor is `5`. The upper bound is
[SMS10, Proposition 4.9(1)], a special case of `cprank_le_of_three_slices`; the lower bound is the
generic rank `isGenericRank_three_odd` at $p = 1$. -/
theorem isMaxRank_three : IsMaxRank [3, 3, 3] 5 := by
  sorry

/-- The maximal rank of a $2 \times m \times n$ tensor is $m + \min(m, \lfloor n/2 \rfloor)$
[Fri12, (5.13)]; equivalently [BFZ24, (4.9)]. -/
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  sorry

/-- The generic rank at the critical boundary is $(m_1-1)(m_2-1)+1$
[Fri12, Corollary 6.4(2)]. By `critical_ceilDiv`, this is the dimension-count value in
`isGenericRank_of_le_critical`. -/
theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  sorry

/-- The generic rank of a $3 \times 2p \times 2p$ tensor is $\lceil 12p^2 / (4p + 1) \rceil$, the
value $r_0$ predicted by a dimension count [Fri12, (5.3)]. The hypothesis $2 \leq p$ is the
ordering $3 \leq 2p$ of the format. -/
theorem isGenericRank_three_even {p : ℕ} (hp : 2 ≤ p) :
    IsGenericRank [3, 2 * p, 2 * p] (12 * p ^ 2 ⌈/⌉ (4 * p + 1)) := by
  sorry

end Arxiv.«0805.3777»
