import Average

open scoped BigOperators
open MvPolynomial

namespace Lavi

def incidence (i : LaviIndex) (e : LaviEntry) : ℕ :=
  (if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0)

def vertexDegree (d : LaviEntry →₀ ℕ) (i : LaviIndex) : ℕ :=
  ∑ e ∈ d.support, incidence i e * d e

private theorem coefficient_flip (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ)
    (d : LaviEntry →₀ ℕ) :
    (flipGram s p).coeff d =
      p.coeff d * d.prod (fun e n => (signs s e.1 * signs s e.2) ^ n) := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  unfold flipGram
  rw [map_sum, coeff_sum]
  simp only [scale_monomial, coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h, zero_mul]

private theorem single_flip_factor (i : LaviIndex) (d : LaviEntry →₀ ℕ) :
    d.prod (fun e n => (signs (fun j => decide (i = j)) e.1 *
      signs (fun j => decide (i = j)) e.2) ^ n) = (-1 : ℝ) ^ vertexDegree d i := by
  unfold vertexDegree Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro e _
  rw [pow_mul, incidence, pow_add]
  simp only [signs, decide_eq_true_eq]
  split <;> split <;> norm_num

theorem even_incidence {p : MvPolynomial LaviEntry ℝ} (h : ∀ s, flipGram s p = p)
    {d : LaviEntry →₀ ℕ} (hd : d ∈ p.support) (i : LaviIndex) :
    Even (vertexDegree d i) := by
  have he := coefficient_flip (fun j => decide (i = j)) p d
  rw [h, single_flip_factor] at he
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
  apply mul_left_cancel₀ (mem_support_iff.mp hd)
  rw [mul_one, ← he]

theorem multiplier_even_incidence_iff :
    wishpool_target_prop ↔
      ∃ p : MvPolynomial LaviEntry ℝ, rename upper p = p ∧
        (∀ d ∈ p.support, ∀ i, Even (vertexDegree d i)) ∧ p.totalDegree ≤ 4 ∧
        (∀ A : Matrix LaviIndex LaviIndex ℝ, A.PosSemidef →
          (∀ i : LaviIndex, 0 < A i i) →
          0 < eval (fun e : LaviEntry => A e.1 e.2) p) ∧
        IsSumSq (aeval (fun e : LaviEntry => laviGram e.1 e.2) p * laviGap) := by
  constructor
  · intro h
    obtain ⟨p, hu, hf, hd, hp, hs⟩ := multiplier_sign_invariant_iff.mp h
    exact ⟨p, hu, fun _ he i => even_incidence hf he i, hd, hp, hs⟩
  · rintro ⟨p, _, _, hd, hp, hs⟩
    exact ⟨p, hd, hp, hs⟩

end Lavi

/-- A multiplier fixed by upper-triangle reindexing uses only upper-triangle entries. -/
theorem Lavi.support_upper {p : MvPolynomial LaviEntry ℝ} (h : rename Lavi.upper p = p)
    {d : LaviEntry →₀ ℕ} (hd : d ∈ p.support) {e : LaviEntry} (he : e ∈ d.support) :
    e.1 ≤ e.2 := by
  have hv := (mem_vars_iff_mem_support e).mpr ⟨d, hd, he⟩
  rw [← h] at hv
  obtain ⟨_, _, rfl⟩ := mem_vars_rename Lavi.upper p hv
  exact Lavi.upper_ordered _

#print axioms Lavi.multiplier_even_incidence_iff
