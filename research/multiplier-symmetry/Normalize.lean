import Target

open scoped BigOperators
open MvPolynomial

namespace Lavi

/-- Index both entries of a symmetric matrix by the location in its upper triangle. -/
def upper (e : LaviEntry) : LaviEntry :=
  if e.1 ≤ e.2 then e else (e.2, e.1)

theorem upper_ordered (e : LaviEntry) : (upper e).1 ≤ (upper e).2 := by
  rcases e with ⟨i, j⟩
  unfold upper
  split
  · assumption
  · exact le_of_lt (lt_of_not_ge (by assumption))

theorem upper_idempotent (e : LaviEntry) : upper (upper e) = upper e :=
  ite_eq_left (upper_ordered e)

private theorem gram_symm (i j : LaviIndex) : laviGram j i = laviGram i j := by
  unfold laviGram
  exact Finset.sum_congr rfl (by intro k _; exact mul_comm _ _)

theorem eval_upper_psd {A : Matrix LaviIndex LaviIndex ℝ}
    (h : A.PosSemidef) (p : MvPolynomial LaviEntry ℝ) :
    eval (fun e : LaviEntry => A e.1 e.2) (rename upper p) =
      eval (fun e : LaviEntry => A e.1 e.2) p := by
  rw [eval_rename]
  apply congrArg (fun f : LaviEntry → ℝ => eval f p)
  funext e
  rcases e with ⟨i, j⟩
  simp only [Function.comp_apply, upper]
  split
  · rfl
  · simpa using h.1.apply i j

theorem aeval_upper_gram (p : MvPolynomial LaviEntry ℝ) :
    aeval (fun e : LaviEntry => laviGram e.1 e.2) (rename upper p) =
      aeval (fun e : LaviEntry => laviGram e.1 e.2) p := by
  rw [aeval_rename]
  apply congrArg (fun f : LaviEntry → LaviPolynomial => aeval f p)
  funext e
  rcases e with ⟨i, j⟩
  simp only [Function.comp_apply, upper]
  split
  · rfl
  · exact gram_symm i j

theorem multiplier_upper_triangle_iff :
    wishpool_target_prop ↔
      ∃ p : MvPolynomial LaviEntry ℝ, rename upper p = p ∧
        p.totalDegree ≤ 4 ∧
        (∀ A : Matrix LaviIndex LaviIndex ℝ, A.PosSemidef →
          (∀ i : LaviIndex, 0 < A i i) →
          0 < eval (fun e : LaviEntry => A e.1 e.2) p) ∧
        IsSumSq (aeval (fun e : LaviEntry => laviGram e.1 e.2) p * laviGap) := by
  constructor
  · rintro ⟨p, hd, hp, hs⟩
    refine ⟨rename upper p, ?_, (totalDegree_rename_le upper p).trans hd, ?_, ?_⟩
    · change ((rename upper).comp (rename upper)) p = rename upper p
      rw [rename_comp_rename, show upper ∘ upper = upper from funext upper_idempotent]
    · intro A hA hdA
      rw [eval_upper_psd hA]
      exact hp A hA hdA
    · rwa [aeval_upper_gram]
  · rintro ⟨p, _, hd, hp, hs⟩
    exact ⟨p, hd, hp, hs⟩

end Lavi

#print axioms Lavi.multiplier_upper_triangle_iff
