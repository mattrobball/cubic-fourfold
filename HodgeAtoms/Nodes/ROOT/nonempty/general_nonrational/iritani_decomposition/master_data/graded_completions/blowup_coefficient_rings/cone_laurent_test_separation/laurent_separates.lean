module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- The scalar Laurent coefficient functionals of a Laurent completion presentation separate
elements: an element all of whose Laurent coefficients vanish is zero. -/
@[blueprint "cone_laurent_test_separation.laurent_separates"]
theorem coneLaurentTestSeparation_laurentSeparates
    (R : Type) [CommRing R]
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (s : S) (hs : ∀ (j : ℕ) (k : ℤ), laur.1.2.2 j k s = 0) :
    s = 0 := by
  revert hs
  rcases laur with ⟨⟨e, φ, c⟩, hint, -, -, -, -, -, hcoeff, hoff, -⟩
  intro hs
  -- each graded piece is detected by the coefficients of its own weight
  have piece : ∀ (w : ℤ) (y : GS w),
      (∀ (j : ℕ) (k : ℤ), (j : ℤ) * degZ + k * degA = w → c j k (y : S) = 0) → y = 0 := by
    intro w y hy
    obtain ⟨x, rfl⟩ := (e w).surjective y
    rw [LinearEquiv.map_eq_zero_iff]
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [map_zero]
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ n
      (TauCeti.ModuleTower.limπ _ n x)
    rw [← hb]
    refine (TauCeti.ModuleTower.quotientsπ_eq_zero_iff _ _).mpr ?_
    intro k hk
    obtain ⟨b', hb'⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (max n (k.toNat + 1))
      (TauCeti.ModuleTower.limπ _ (max n (k.toNat + 1)) x)
    have hn := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left _ _) hb'
    have hk' := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_right _ _) hb'
    have hdiff : b - b' ∈ _ := (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff _ _).mp
      (hb.trans hn.symm)
    have h1 : (((b - b' : _) : LaurentPolynomial (Polynomial R))).coeff k = 0 := hdiff k hk
    have h2 : ((b' : LaurentPolynomial (Polynomial R))).coeff k = 0 := by
      ext j
      rw [Polynomial.coeff_zero]
      by_cases hw : (j : ℤ) * degZ + k * degA = w
      · subst hw
        rw [← hcoeff j k x b' (by rw [← TauCeti.ModuleTower.limπ_apply]; exact hk'.symm)]
        exact hy j k rfl
      · by_contra hne
        exact hw (b'.2 k j hne)
    have h3 : ((b : LaurentPolynomial (Polynomial R))).coeff k = 0 := by
      rw [Submodule.coe_sub, AddMonoidAlgebra.coeff_sub (R := Polynomial R), Finsupp.sub_apply, h2,
        sub_zero] at h1
      exact h1
    exact h3
  obtain ⟨t, rfl⟩ := hint.2 s
  have key : ∀ (j : ℕ) (k : ℤ),
      c j k (DirectSum.coeAddMonoidHom GS t) = c j k (t ((j : ℤ) * degZ + k * degA) : S) := by
    intro j k
    clear hs
    induction t using DirectSum.induction_on with
    | zero => simp
    | of v y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hv : v = (j : ℤ) * degZ + k * degA
      · subst hv
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_apply, dif_neg hv]
        obtain ⟨x, rfl⟩ := (e v).surjective y
        rw [hoff j k v x hv, ZeroMemClass.coe_zero, map_zero]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, DirectSum.add_apply, Submodule.coe_add, map_add]
  have ht : t = 0 := by
    refine DFinsupp.ext fun w => ?_
    rw [DirectSum.zero_apply]
    refine piece w (t w) ?_
    rintro j k rfl
    rw [← key]
    exact hs j k
  rw [ht, map_zero]

end HodgeAtoms.BlowupCoefficientRings
