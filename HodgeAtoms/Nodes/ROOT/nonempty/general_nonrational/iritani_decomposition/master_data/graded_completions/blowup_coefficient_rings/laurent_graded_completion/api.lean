module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion

public section

universe u

namespace HodgeAtoms.BlowupCoefficientRings

section
variable {R : Type u} [CommRing R] {degZ degA : ℤ}

/-- Returns the carrier type K₀ of the graded Laurent completion. -/
abbrev LaurentGradedCompletionData.carrier (data : LaurentGradedCompletionData R degZ degA) : Type u :=
  data.1

/-- Returns the stored commutative ring structure on K₀. -/
abbrev LaurentGradedCompletionData.commRing (data : LaurentGradedCompletionData R degZ degA) : CommRing data.carrier :=
  data.2.1

/-- Returns the stored R-algebra structure on K₀, using its stored commutative ring structure. -/
abbrev LaurentGradedCompletionData.algebra (data : LaurentGradedCompletionData R degZ degA) : letI := data.commRing; Algebra R data.carrier :=
  data.2.2.1

/-- Returns the integer-indexed family of homogeneous R-submodules of K₀, using the stored ring
and algebra structures. -/
abbrev LaurentGradedCompletionData.grading (data : LaurentGradedCompletionData R degZ degA) : letI := data.commRing; letI := data.algebra; ℤ → Submodule R data.carrier :=
  data.2.2.2.1

/-- Returns the Laurent completion presentation on K₀ for its stored ring structure, algebra
structure, and grading. -/
abbrev LaurentGradedCompletionData.presentation (data : LaurentGradedCompletionData R degZ degA) : @LaurentCompletionPresentation R _ degZ degA data.carrier
      data.commRing data.algebra data.grading :=
  data.2.2.2.2

end

section
variable {R : Type u} [CommRing R] {degZ degA : ℤ}
  {K0 : Type u} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}

/-- For each integer degree, returns the R-linear equivalence from the inverse limit of the
homogeneous Laurent quotient tower to the specified homogeneous submodule of K₀. -/
abbrev LaurentCompletionPresentation.degreeEquiv (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.1.1) :=
  p.1.1

/-- Returns the specified R-algebra homomorphism from the Laurent polynomial ring over the
polynomial ring R[Z] to K₀. -/
abbrev LaurentCompletionPresentation.polynomialMap (p : LaurentCompletionPresentation R degZ degA K0 G) : LaurentPolynomial (Polynomial R) →ₐ[R] K0 :=
  p.1.2.1

/-- For a nonnegative Z-exponent j and an integer A-exponent k, returns the specified R-linear
map from K₀ to R that reads the coefficient of Z^j A^k. -/
abbrev LaurentCompletionPresentation.coefficient (p : LaurentCompletionPresentation R degZ degA K0 G) : ℕ → ℤ → K0 →ₗ[R] R :=
  p.1.2.2

/-- The specified integer grading of K₀ is internal. -/
theorem LaurentCompletionPresentation.isInternal (p : LaurentCompletionPresentation R degZ degA K0 G) : DirectSum.IsInternal G :=
  p.2.1

/-- The unit of K₀ lies in degree zero. -/
theorem LaurentCompletionPresentation.one_mem (p : LaurentCompletionPresentation R degZ degA K0 G) : (1 : K0) ∈ G 0 :=
  p.2.2.1

/-- The image of every scalar under the R-algebra map to K₀ lies in degree zero. -/
theorem LaurentCompletionPresentation.algebraMap_mem (p : LaurentCompletionPresentation R degZ degA K0 G) : ∀ r : R, algebraMap R K0 r ∈ G 0 :=
  p.2.2.2.1

/-- The product of homogeneous elements of degrees u and v lies in degree u + v. -/
theorem LaurentCompletionPresentation.mul_mem (p : LaurentCompletionPresentation R degZ degA K0 G) : ∀ u v (x : G u) (y : G v), (x : K0) * (y : K0) ∈ G (u + v) :=
  p.2.2.2.2.1

/-- On a homogeneous Laurent polynomial of degree w, the polynomial map agrees with the
canonical map into the degree-w quotient limit followed by the specified degree equivalence into
K₀. -/
theorem LaurentCompletionPresentation.polynomialMap_eq (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.2.2.2.2.2.1) :=
  p.2.2.2.2.2.1

/-- For degrees u and v, take compatible quotient sequences x and y and homogeneous Laurent
polynomials a and b whose A-exponents are bounded below by −m₁ and −m₂. Suppose a and b
represent x and y at precisions n + m₂ and n + m₁, respectively. With their polynomial product
and the product of the images of x and y lying in degree u + v, the inverse degree equivalence
sends the latter product to a sequence represented at precision n by a times b. -/
theorem LaurentCompletionPresentation.product_truncation (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.2.2.2.2.2.2.1) :=
  p.2.2.2.2.2.2.1

/-- For a nonnegative j and an integer k, let w = j degZ + k degA. If a homogeneous Laurent
polynomial f of degree w represents a compatible quotient sequence x at precision k.toNat + 1,
the specified coefficient of the image of x under the degree equivalence equals the Z^j A^k
coefficient of f. -/
theorem LaurentCompletionPresentation.coefficient_eq (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.2.2.2.2.2.2.2.1) :=
  p.2.2.2.2.2.2.2.1

/-- For a nonnegative j and an integer k, the specified Z^j A^k coefficient of the image of a
compatible quotient sequence in degree w is zero if w differs from j degZ + k degA. -/
theorem LaurentCompletionPresentation.coefficient_eq_zero (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.2.2.2.2.2.2.2.2.1) :=
  p.2.2.2.2.2.2.2.2.1

/-- There exists an R-linear equivalence from K₀ to the native filtered graded module completion
for the same homogeneous Laurent pieces and descending order filtration. -/
theorem LaurentCompletionPresentation.completionEquiv (p : LaurentCompletionPresentation R degZ degA K0 G) : type_of% (p.2.2.2.2.2.2.2.2.2) :=
  p.2.2.2.2.2.2.2.2.2

/-- A homogeneous element of the graded Laurent completion all of whose scalar coefficients
vanish is zero. -/
theorem LaurentCompletionPresentation.eq_zero_of_mem_of_coefficient
    (p : LaurentCompletionPresentation R degZ degA K0 G) (w : ℤ) (x : G w)
    (hx : ∀ j k, p.coefficient j k (x : K0) = 0) : x = 0 := by
  classical
  let c := (p.degreeEquiv w).symm x
  suffices hc : c = 0 by
    have : x = p.degreeEquiv w c := by simp only [c, LinearEquiv.apply_symm_apply]
    rw [this, hc, map_zero]
  apply TauCeti.ModuleTower.lim_ext
  intro n
  rw [map_zero]
  obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (n + 1)
    ((TauCeti.ModuleTower.quotients _ _).limπ (n + 1) c)
  have hcoeff : ∀ k : ℤ, k < (n : ℤ) →
      (a : LaurentPolynomial (Polynomial R)).coeff k = 0 := by
    intro k hk
    ext j
    rw [Polynomial.coeff_zero]
    by_contra hne
    have hw := a.2 k j hne
    have hle : k.toNat + 1 ≤ n + 1 := by omega
    have hrep := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle ha
    subst hw
    have := p.coefficient_eq j k c a (by rw [← TauCeti.ModuleTower.limπ_apply]; exact hrep.symm)
    rw [show (p.degreeEquiv _ c : K0) = x by simp only [c, LinearEquiv.apply_symm_apply],
      hx] at this
    exact hne this.symm
  have hle : n ≤ n + 1 := Nat.le_succ n
  rw [← TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle ha]
  exact LinearMap.mem_ker.1 ((TauCeti.ModuleTower.ker_quotientsπ _ _ n).ge
    (fun k hk => hcoeff k hk))


/-- An element of K₀ (not necessarily homogeneous) all of whose specified coefficients vanish is
zero. -/
theorem LaurentCompletionPresentation.eq_zero_of_coefficient
    (p : LaurentCompletionPresentation R degZ degA K0 G) (x : K0)
    (hx : ∀ j k, p.coefficient j k x = 0) : x = 0 := by
  classical
  have hzero : ∀ (w : ℤ) (y : G w) (j : ℕ) (k : ℤ), w ≠ (j : ℤ) * degZ + k * degA →
      p.coefficient j k (y : K0) = 0 := by
    intro w y j k hne
    have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at h
  obtain ⟨c, rfl⟩ := p.isInternal.2 x
  have hsum : ∀ (j : ℕ) (k : ℤ), p.coefficient j k (DirectSum.coeAddMonoidHom G c) =
      p.coefficient j k (c ((j : ℤ) * degZ + k * degA) : K0) := by
    intro j k
    conv_lhs => rw [← DirectSum.sum_support_of c]
    rw [map_sum, map_sum,
      Finset.sum_eq_single ((j : ℤ) * degZ + k * degA)]
    · rw [DirectSum.coeAddMonoidHom_of]
    · intro w _ hw
      rw [DirectSum.coeAddMonoidHom_of]
      exact hzero w (c w) j k hw
    · intro hw
      simp only [DFinsupp.notMem_support_iff.1 hw, map_zero]
  have hc : c = 0 := by
    ext w
    rw [DirectSum.zero_apply]
    refine congrArg Subtype.val (p.eq_zero_of_mem_of_coefficient w (c w) fun j k => ?_)
    by_cases hw : w = (j : ℤ) * degZ + k * degA
    · subst hw
      rw [← hsum]
      exact hx j k
    · exact hzero w (c w) j k hw
  rw [hc, map_zero]

end

end HodgeAtoms.BlowupCoefficientRings
