module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Funext
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The character lattice of the rank-`r` split torus is the free `ℤ`-module on the
coordinates. -/
def characterLatticeEquiv (r : ℕ) :
    (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ]
      Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
  (AddEquiv.additiveMultiplicative (ULift.{u} (Fin r) →₀ ℤ)).symm.toIntLinearEquiv

/-- The coordinate basis of the rational character lattice. -/
def characterLatticeBasis (r : ℕ) :
    Module.Basis (ULift.{u} (Fin r)) ℚ
      (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :=
  Algebra.TensorProduct.basis ℚ (Finsupp.basisSingleOne.map (characterLatticeEquiv r))

/-- The coordinate basis vector is `1 ⊗` the coordinate character. -/
theorem characterLatticeBasis_apply {r : ℕ} (i : ULift.{u} (Fin r)) :
    characterLatticeBasis r i = (1 : ℚ) ⊗ₜ characterLatticeEquiv r (Finsupp.single i 1) := by
  simp [characterLatticeBasis]

/-- A rational character is the sum of its coordinates times the basis vectors. -/
theorem tmul_characterLatticeEquiv {r : ℕ} (χ : ULift.{u} (Fin r) →₀ ℤ) :
    (1 : ℚ) ⊗ₜ[ℤ] characterLatticeEquiv r χ =
      χ.sum fun i n => (n : ℚ) • characterLatticeBasis r i := by
  conv_lhs => rw [← Finsupp.sum_single χ]
  rw [map_finsuppSum]
  simp only [Finsupp.sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [characterLatticeBasis_apply, ← Finsupp.smul_single_one, map_zsmul,
    TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]

/-- The degree-one coefficient of a character, in coordinates. -/
theorem characterGenerator_eq_sum {r : ℕ} (χ : ULift.{u} (Fin r) →₀ ℤ) :
    equivariantChowCharacterGenerator (r := r) (Additive.ofMul (Multiplicative.ofAdd χ)) =
      χ.sum fun i n => (n : ℚ) • SymmetricAlgebra.ι ℚ _ (characterLatticeBasis r i) := by
  change SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] characterLatticeEquiv r χ) = _
  rw [tmul_characterLatticeEquiv, map_finsuppSum]
  simp only [map_smul]


/-- Generic cocharacter test for equivariant coefficients (the rank-two saving of the
equivariant-W audit, section D: a polynomial identity on the characters of a torus may be
checked on one-parameter subgroups). Let `p` be a rational polynomial on the character
lattice of the rank-`r` split torus, and let `bad` be a finite set of nonzero characters. If, for every
cocharacter `c` pairing nontrivially with every character in `bad`, the restriction of `p` to
the one-parameter subgroup `c` (the algebra map sending a character `χ` to the character
`⟨χ, c⟩` of the rank-one torus) is zero, then `p = 0`. -/
@[blueprint "generic_cocharacter_coefficient_vanishing"]
theorem coefficients_eq_zero_of_generic_cocharacters {r : ℕ}
    (p : EquivariantChowCoefficients.{u} r)
    (bad : Finset (ULift.{u} (Fin r) →₀ ℤ)) (hbad : ∀ χ ∈ bad, χ ≠ 0)
    (h : ∀ c : ULift.{u} (Fin r) → ℤ,
      (∀ χ ∈ bad, (χ.sum fun i n => n * c i) ≠ 0) →
      ∀ φ : EquivariantChowCoefficients.{u} r →ₐ[ℚ] EquivariantChowCoefficients.{u} 1,
        (∀ χ : ULift.{u} (Fin r) →₀ ℤ,
          φ (equivariantChowCharacterGenerator (r := r) (Additive.ofMul (Multiplicative.ofAdd χ))) =
            equivariantChowCharacterGenerator (r := 1)
              (Additive.ofMul (Multiplicative.ofAdd
                (Finsupp.single (ULift.up 0) (χ.sum fun i n => n * c i))))) →
        φ p = 0) :
    p = 0 := by
  classical
  let b := characterLatticeBasis.{u} r
  let b1 := characterLatticeBasis.{u} 1
  let E := SymmetricAlgebra.equivMvPolynomial b
  let g1 : EquivariantChowCoefficients.{u} 1 := SymmetricAlgebra.ι ℚ _ (b1 (ULift.up 0))
  let ev : EquivariantChowCoefficients.{u} 1 →ₐ[ℚ] ℚ :=
    SymmetricAlgebra.lift (b1.constr ℚ fun _ => (1 : ℚ))
  have hev : ev g1 = 1 := by
    simp only [ev, g1, SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis]
  have key : ∀ c : ULift.{u} (Fin r) → ℤ, (∀ χ ∈ bad, (χ.sum fun i n => n * c i) ≠ 0) →
      MvPolynomial.eval (fun i => (c i : ℚ)) (E p) = 0 := by
    intro c hc
    let φ : EquivariantChowCoefficients.{u} r →ₐ[ℚ] EquivariantChowCoefficients.{u} 1 :=
      SymmetricAlgebra.lift (b.constr ℚ fun i => (c i : ℚ) • g1)
    have hφ : ∀ χ : ULift.{u} (Fin r) →₀ ℤ,
        φ (equivariantChowCharacterGenerator (r := r) (Additive.ofMul (Multiplicative.ofAdd χ))) =
          equivariantChowCharacterGenerator (r := 1)
            (Additive.ofMul (Multiplicative.ofAdd
              (Finsupp.single (ULift.up 0) (χ.sum fun i n => n * c i)))) := by
      intro χ
      rw [characterGenerator_eq_sum, characterGenerator_eq_sum,
        Finsupp.sum_single_index (by simp), map_finsuppSum]
      simp only [map_smul, φ, SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis,
        smul_smul, Finsupp.sum, ← Finset.sum_smul, g1, b, b1]
      push_cast
      rfl
    have hp := h c hc φ hφ
    have hcomp : ev.comp (φ.comp E.symm.toAlgHom) =
        MvPolynomial.aeval fun i => (c i : ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ, E, hev]
    have hc' := congrArg (fun f => f (E p)) hcomp
    have hsymm : (E.symm.toAlgHom : _ →ₐ[ℚ] _) (E p) = p := E.symm_apply_apply p
    simp only [AlgHom.comp_apply] at hc'
    rw [hsymm, hp, map_zero] at hc'
    simpa using hc'.symm
  let L : (ULift.{u} (Fin r) →₀ ℤ) → MvPolynomial (ULift.{u} (Fin r)) ℚ :=
    fun χ => χ.sum fun i n => (n : ℚ) • MvPolynomial.X i
  have hL : ∀ χ (x : ULift.{u} (Fin r) → ℚ),
      MvPolynomial.eval x (L χ) = χ.sum fun i n => (n : ℚ) * x i := by
    intro χ x
    simp [L, map_finsuppSum]
  have hQ : E p * ∏ χ ∈ bad, L χ = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro x hx
    choose c hc using fun i => hx i (Set.mem_univ i)
    have hx' : x = fun i => (c i : ℚ) := funext fun i => (hc i).symm
    subst hx'
    rw [map_mul, map_zero, map_prod]
    by_cases hgood : ∀ χ ∈ bad, (χ.sum fun i n => n * c i) ≠ 0
    · rw [key c hgood, zero_mul]
    · push Not at hgood
      obtain ⟨χ, hχ, h0⟩ := hgood
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hχ ?_)
      rw [hL]
      simp only [Finsupp.sum] at h0 ⊢
      exact_mod_cast h0
  have hLne : ∀ χ ∈ bad, L χ ≠ 0 := by
    intro χ hχ hz
    have h2 := congrArg (MvPolynomial.eval fun i => (χ i : ℚ)) hz
    rw [hL, map_zero] at h2
    apply hbad χ hχ
    have hsq : ∑ i ∈ χ.support, ((χ i : ℚ) * χ i) = 0 := h2
    ext i
    by_contra hi
    have hmem : i ∈ χ.support := Finsupp.mem_support_iff.mpr hi
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg ((χ j : ℚ)))).mp hsq i hmem
    simp only [mul_self_eq_zero, Int.cast_eq_zero] at h3
    exact hi h3
  have hP : E p = 0 := by
    rcases mul_eq_zero.mp hQ with h1 | h1
    · exact h1
    · exact absurd h1 (Finset.prod_ne_zero_iff.mpr hLne)
  simpa using congrArg E.symm hP

end HodgeAtoms.Stack
