import Normalize

open scoped BigOperators
open MvPolynomial

namespace Lavi

noncomputable def signs (s : LaviIndex → Bool) (i : LaviIndex) : ℝ :=
  if s i then -1 else 1

theorem signs_sq (s : LaviIndex → Bool) (i : LaviIndex) : signs s i * signs s i = 1 := by
  unfold signs
  split <;> norm_num

noncomputable def flipGram (s : LaviIndex → Bool) :
    MvPolynomial LaviEntry ℝ →ₐ[ℝ] MvPolynomial LaviEntry ℝ :=
  aeval (fun e => C (signs s e.1 * signs s e.2) * X e)

noncomputable def flipFrame (s : LaviIndex → Bool) : LaviPolynomial →ₐ[ℝ] LaviPolynomial :=
  aeval (fun e => e.elim (fun a => C (signs s a.2) * X (Sum.inl a)) (X ∘ Sum.inr))

private theorem prod_signed (s : LaviIndex → Bool) (g h : LaviPerm) :
    (∏ i, (C (signs s (g i) * signs s (h i)) : LaviPolynomial)) = 1 := by
  simp only [map_mul, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp g (fun i => (C (signs s i) : LaviPolynomial)),
    Equiv.prod_comp h (fun i => (C (signs s i) : LaviPolynomial)), ← Finset.prod_mul_distrib]
  simp only [← map_mul, signs_sq, map_one, Finset.prod_const_one]

private theorem flipFrame_gram (s : LaviIndex → Bool) (i j : LaviIndex) :
    flipFrame s (laviGram i j) = C (signs s i * signs s j) * laviGram i j := by
  unfold laviGram
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, flipFrame, aeval_X, Sum.elim_inl]
  ring

private theorem flipFrame_perm_product (s : LaviIndex → Bool) (g h : LaviPerm) :
    flipFrame s (∏ i, laviGram (g i) (h i)) = ∏ i, laviGram (g i) (h i) := by
  simp only [map_prod, flipFrame_gram, Finset.prod_mul_distrib, prod_signed, one_mul]

private theorem flipFrame_permanent (s : LaviIndex → Bool) :
    flipFrame s laviGram.permanent = laviGram.permanent := by
  unfold Matrix.permanent
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact flipFrame_perm_product s g 1

private theorem flipFrame_x (s : LaviIndex → Bool) (g : LaviPerm) :
    flipFrame s (laviX g) = laviX g := by
  exact aeval_X _ (Sum.inr g)

private theorem flipFrame_z (s : LaviIndex → Bool) (g : LaviPerm) :
    flipFrame s (laviZ g) = laviZ g := by
  simp only [laviZ, map_sub, flipFrame_x]
  split <;> simp only [map_zero, map_sum]
  apply congrArg (laviX g - ·)
  apply Finset.sum_congr rfl
  intro h _
  split <;> simp only [flipFrame_x, map_neg]

theorem flipFrame_gap (s : LaviIndex → Bool) : flipFrame s laviGap = laviGap := by
  simp only [laviGap, map_sub, map_mul, flipFrame_permanent, map_sum, map_pow, flipFrame_z,
    flipFrame_perm_product]

theorem frame_gram_commute (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ) :
    flipFrame s (aeval (fun e : LaviEntry => laviGram e.1 e.2) p) =
      aeval (fun e : LaviEntry => laviGram e.1 e.2) (flipGram s p) := by
  let γ : MvPolynomial LaviEntry ℝ →ₐ[ℝ] LaviPolynomial :=
    aeval (fun e => laviGram e.1 e.2)
  change ((flipFrame s).comp γ) p = (γ.comp (flipGram s)) p
  have h : (flipFrame s).comp γ = γ.comp (flipGram s) := by
    ext e
    simp only [AlgHom.comp_apply, γ, aeval_X, flipFrame_gram, flipGram, map_mul, aeval_C,
      algebraMap_eq]
  rw [h]

theorem sum_sq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {q : R}
    (hq : IsSumSq q) : IsSumSq (f q) := by
  induction hq with
  | zero => rw [map_zero]; exact IsSumSq.zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih

theorem signed_multiplier_sos (s : LaviIndex → Bool) (p : MvPolynomial LaviEntry ℝ)
    (hp : IsSumSq (aeval (fun e : LaviEntry => laviGram e.1 e.2) p * laviGap)) :
    IsSumSq (aeval (fun e : LaviEntry => laviGram e.1 e.2) (flipGram s p) * laviGap) := by
  have h := sum_sq_map (flipFrame s).toRingHom hp
  change IsSumSq (flipFrame s (aeval (fun e : LaviEntry => laviGram e.1 e.2) p * laviGap)) at h
  rwa [map_mul, frame_gram_commute, flipFrame_gap] at h

end Lavi

#print axioms Lavi.signed_multiplier_sos
