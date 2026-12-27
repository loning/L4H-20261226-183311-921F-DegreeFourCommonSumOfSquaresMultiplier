import Signs

open scoped BigOperators
open MvPolynomial

namespace Lavi

theorem scale_monomial (c : LaviEntry → ℝ) (d : LaviEntry →₀ ℕ) (a : ℝ) :
    aeval (fun e => C (c e) * X e) (monomial d a) =
      monomial d (a * d.prod (fun e n => c e ^ n)) := by
  rw [aeval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    algebraMap_eq, prod_X_pow_eq_monomial, C_mul_monomial,
    mul_one]

private theorem degree_scale (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ) :
    (flipGram s p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  unfold flipGram
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [scale_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

private theorem eval_flipGram (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ)
    (A : Matrix LaviIndex LaviIndex ℝ) :
    eval (fun e : LaviEntry => A e.1 e.2) (flipGram s p) =
      eval (fun e : LaviEntry => signs s e.1 * A e.1 e.2 * signs s e.2) p := by
  let α : MvPolynomial LaviEntry ℝ →ₐ[ℝ] ℝ := aeval (fun e : LaviEntry => A e.1 e.2)
  let β : MvPolynomial LaviEntry ℝ →ₐ[ℝ] ℝ :=
    aeval (fun e : LaviEntry => signs s e.1 * A e.1 e.2 * signs s e.2)
  change (α.comp (flipGram s)) p = β p
  have h : α.comp (flipGram s) = β := by
    apply MvPolynomial.algHom_ext; intro e
    simp only [α, β, AlgHom.comp_apply, flipGram, aeval_X, map_mul, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h]

private theorem flip_positive (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ)
    (hp : ∀ A : Matrix LaviIndex LaviIndex ℝ, A.PosSemidef →
      (∀ i : LaviIndex, 0 < A i i) → 0 < eval (fun e : LaviEntry => A e.1 e.2) p)
    (A : Matrix LaviIndex LaviIndex ℝ) (hA : A.PosSemidef) (hd : ∀ i, 0 < A i i) :
    0 < eval (fun e : LaviEntry => A e.1 e.2) (flipGram s p) := by
  rw [eval_flipGram]
  have hcong := hA.conjTranspose_mul_mul_same (Matrix.diagonal (signs s))
  have htranspose : (Matrix.diagonal (signs s)).conjTranspose = Matrix.diagonal (signs s) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [htranspose] at hcong


  let B : Matrix LaviIndex LaviIndex ℝ := fun i j => signs s i * A i j * signs s j
  have heq : Matrix.diagonal (signs s) * A * Matrix.diagonal (signs s) = B := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, B]
  rw [heq] at hcong
  apply hp B hcong
  intro i
  have hdiag : B i i = A i i := by
    simp only [B]
    calc
      signs s i * A i i * signs s i = (signs s i * signs s i) * A i i := by ring
      _ = A i i := by rw [signs_sq, one_mul]
  rw [hdiag]
  exact hd i

private theorem signs_xor (s t : LaviIndex → Bool) (i : LaviIndex) :
    signs s i * signs t i = signs (fun j => Bool.xor (s j) (t j)) i := by
  unfold signs
  cases hs : s i <;> cases ht : t i <;> norm_num [hs, ht]

private def xorEquiv (s : LaviIndex → Bool) : (LaviIndex → Bool) ≃ (LaviIndex → Bool) where
  toFun t := fun i => Bool.xor (s i) (t i)
  invFun t := fun i => Bool.xor (s i) (t i)
  left_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [hs, ht]
  right_inv t := by funext i; cases hs : s i <;> cases ht : t i <;> simp [hs, ht]

private theorem flipGram_comp (s t : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ) :
    flipGram s (flipGram t p) = flipGram (xorEquiv s t) p := by
  change ((flipGram s).comp (flipGram t)) p = flipGram (xorEquiv s t) p
  apply congrArg (fun φ : MvPolynomial LaviEntry ℝ →ₐ[ℝ] MvPolynomial LaviEntry ℝ => φ p)
  apply MvPolynomial.algHom_ext; intro e
  simp only [AlgHom.comp_apply, flipGram, aeval_X, map_mul, aeval_C, algebraMap_eq]
  rw [← mul_assoc, ← map_mul C (signs s e.1) (signs s e.2), ← map_mul, ← map_mul]
  have sign_product :
      (signs t e.1 * signs t e.2) * (signs s e.1 * signs s e.2) =
        (signs s e.1 * signs t e.1) * (signs s e.2 * signs t e.2) := by ring
  rw [sign_product, signs_xor, signs_xor]
  simp only [xorEquiv, Equiv.coe_fn_mk, map_mul]

private theorem upper_flip_commute (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ) :
    rename upper (flipGram s p) = flipGram s (rename upper p) := by
  change ((rename upper).comp (flipGram s)) p = ((flipGram s).comp (rename upper)) p
  apply congrArg (fun φ : MvPolynomial LaviEntry ℝ →ₐ[ℝ] MvPolynomial LaviEntry ℝ => φ p)
  apply MvPolynomial.algHom_ext; intro e
  simp only [AlgHom.comp_apply, flipGram, aeval_X, map_mul, rename_C, rename_X]
  rcases e with ⟨i, j⟩
  unfold upper
  split
  · rfl
  · change C (signs s i) * C (signs s j) * X (j, i) = C (signs s j) * C (signs s i) * X (j, i)
    rw [mul_comm (C (signs s i)) (C (signs s j))]

noncomputable def signSum (p : MvPolynomial LaviEntry ℝ) : MvPolynomial LaviEntry ℝ :=
  ∑ s : LaviIndex → Bool, flipGram s p

theorem multiplier_sign_invariant_iff :
    wishpool_target_prop ↔
      ∃ p : MvPolynomial LaviEntry ℝ, rename upper p = p ∧
        (∀ s, flipGram s p = p) ∧ p.totalDegree ≤ 4 ∧
        (∀ A : Matrix LaviIndex LaviIndex ℝ, A.PosSemidef →
          (∀ i : LaviIndex, 0 < A i i) →
          0 < eval (fun e : LaviEntry => A e.1 e.2) p) ∧
        IsSumSq (aeval (fun e : LaviEntry => laviGram e.1 e.2) p * laviGap) := by
  constructor
  · intro h
    obtain ⟨p, hu, hd, hp, hs⟩ := multiplier_upper_triangle_iff.mp h
    refine ⟨signSum p, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [signSum, map_sum, upper_flip_commute, hu]
    · intro s
      simp only [signSum, map_sum, flipGram_comp]
      exact Equiv.sum_comp (xorEquiv s) (fun t => flipGram t p)
    · exact totalDegree_finsetSum_le (fun s _ => (degree_scale s p).trans hd)
    · intro A hA hdiag
      unfold signSum
      rw [map_sum]
      exact Finset.sum_pos (fun s _ => flip_positive s p hp A hA hdiag) Finset.univ_nonempty
    · unfold signSum
      rw [map_sum, Finset.sum_mul]
      exact IsSumSq.sum (fun s _ => signed_multiplier_sos s p hs)
  · rintro ⟨p, _, _, hd, hp, hs⟩
    exact ⟨p, hd, hp, hs⟩

end Lavi

#print axioms Lavi.multiplier_sign_invariant_iff
