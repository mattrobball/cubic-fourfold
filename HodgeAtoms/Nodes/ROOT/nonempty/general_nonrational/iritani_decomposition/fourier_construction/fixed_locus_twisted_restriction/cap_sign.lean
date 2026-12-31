module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_slots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_comm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_letter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.component_shift.api

public section
open AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms

/-- Sorting the tower Borel insertions into their slots costs just the
weighted inversion sign. The output remains on the right throughout. -/
theorem bigJFixed_cap_sign (M : TopCat.{0}) [MulAction ℂˣ M] [ContinuousSMul ℂˣ M]
    (ht : ∀ (t : ℂˣ) (x : M), t • x = x)
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n m h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (f : Fin h → C(M,Y)) (hf : ∀ i (t : ℂˣ) x, f i (t • x) = t • f i x)
    (b : Fin h → BorelCohomologyRing Y ℂ) (w : Fin h → ℕ)
    (hb : ∀ i k, k ≠ w i → b i k = 0)
    (z : Polynomial (OrdinaryCohomologyRing M ℂ))
    (arm : Fin n → Polynomial (OrdinaryCohomologyRing M ℂ))
    (free : Fin (m+1) → Polynomial (OrdinaryCohomologyRing M ℂ)) :
    let c := fun i => (borelTrivialActionPolynomialEquiv M ht).symm
      (borelCohomologyRingPullback (R := ℂ) (f i) (hf i) (b i))
    let L := fun i => Finset.univ.filter fun a => σ a = i
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    (∀ a, σ a ∉ Set.range u → free (σ a).castSucc = c a) →
    free (Fin.last m) = z →
    (∀ j, arm j = (List.ofFn fun a : Fin (L (u j)).card =>
      c ((L (u j)).orderEmbOfFin rfl a)).prod) →
    let inv := ∑ a : Fin h, ∑ b : Fin h, if a < b ∧ σ b < σ a then w a * w b else 0
    let word := Function.extend (u.trans Fin.castSuccEmb) arm free
    ∀ x : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ] (Homology ℚ M v : Type)),
      bigJFixed_componentScalar M x ((List.ofFn c).prod * z) =
        ((-1 : ℂ)^inv) • bigJFixed_componentScalar M x (List.ofFn word).prod := by
  intro c L card fr last ha inv word x
  have hp (i) : (c i).map (ordinaryCohomologyParity M).toRingEquiv.toRingHom =
      (-1 : ℂ)^w i • c i := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply]
    exact bigJFixed_restrict_parity ht (f i) (hf i) (b i) _ (hb i) k
  have hc (i j) : c i * c j =
      (if Odd (w i : ℤ) ∧ Odd (w j : ℤ) then (-1 : ℤ) else 1) • (c j * c i) := by
    rw [bigJFixed_polynomial_comm M _ _ _ (hp i),hp j]
    rcases Nat.even_or_odd (w i) with hi|hi
    · simp [hi,Nat.not_odd_iff_even.mpr hi]
    rcases Nat.even_or_odd (w j) with hj|hj
    · simp [hj.neg_one_pow,Nat.not_odd_iff_even.mpr hj]
    simp [hi,hj,Nat.not_even_iff_odd.mpr hi,hj.neg_one_pow]
    exact neg_mul (c j) (c i)
  have eq : (List.ofFn word).prod = ((-1 : ℂ)^inv) • ((List.ofFn c).prod * z) := by
    exact (bigJFixed_cap_slots u σ c z arm free card fr last ha).trans
      ((congrArg (· * z) (bigJFixed_sort_fibres σ w c hc).symm).trans (smul_mul_assoc _ _ _))
  have rev : (List.ofFn c).prod * z = ((-1 : ℂ)^inv) • (List.ofFn word).prod := by
    rw [eq,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  rw [rev]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  exact bigJFixed_componentScalar_smul_coeff M x _ _ k

end HodgeAtoms
