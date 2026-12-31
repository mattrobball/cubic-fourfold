module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public section

open CategoryTheory
open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Laurent scalar rigidity: a complex-linear self-derivation of the graded Laurent
completion `laur.1` (with `z` of degree `2` and `a` of degree `degA < 0`) satisfying the
Leibniz rule and killing both `z` and `a` is zero. -/
@[blueprint "HodgeAtoms.laurentDerivation_eq_zero_of_kills_z_a"]
theorem laurentDerivation_eq_zero_of_kills_z_a
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (Dlin : laur.1 →ₗ[ℂ] laur.1),
      (∀ u v : laur.1, Dlin (u * v) = Dlin u * v + u * Dlin v) →
      Dlin (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.C Polynomial.X)) = 0 →
      Dlin (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1)) = 0 →
      ∀ s : laur.1, Dlin s = 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro Dlin hleib hDz hDa
  set pr := laur.2.2.2.2 with hpr
  have hD1 : Dlin 1 = 0 := by
    have h := hleib 1 1
    simp only [mul_one, one_mul] at h
    have h2 : Dlin 1 + Dlin 1 = Dlin 1 + 0 := by
      rw [add_zero]
      exact h.symm
    exact add_left_cancel h2
  have hDpow : ∀ (u : laur.1) (n : ℕ), Dlin u = 0 → Dlin (u ^ n) = 0 := by
    intro u n hu
    induction n with
    | zero => simp [hD1]
    | succ n ih => rw [pow_succ, hleib, ih, hu]; simp
  have hainv : Dlin (pr.polynomialMap (LaurentPolynomial.T (-1))) = 0 := by
    have hprod : pr.polynomialMap (LaurentPolynomial.T (-1)) *
        pr.polynomialMap (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul]
      have h11 : (LaurentPolynomial.T (-1) : LaurentPolynomial (Polynomial ℂ)) *
          LaurentPolynomial.T 1 = 1 := by
        rw [show (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial (Polynomial ℂ)) =
            AddMonoidAlgebra.single (-1 : ℤ) (1 : Polynomial ℂ) from rfl,
          show (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial (Polynomial ℂ)) =
            AddMonoidAlgebra.single (1 : ℤ) (1 : Polynomial ℂ) from rfl,
          AddMonoidAlgebra.single_mul_single]
        simp
      rw [h11, map_one]
    have h := hleib (pr.polynomialMap (LaurentPolynomial.T (-1)))
      (pr.polynomialMap (LaurentPolynomial.T 1))
    rw [hprod, hD1, hDa] at h
    simp only [mul_zero, add_zero] at h
    calc Dlin (pr.polynomialMap (LaurentPolynomial.T (-1)))
        = pr.polynomialMap (LaurentPolynomial.T (-1)) *
          pr.polynomialMap (LaurentPolynomial.T 1) *
          Dlin (pr.polynomialMap (LaurentPolynomial.T (-1))) := by
          rw [hprod]; simp
      _ = pr.polynomialMap (LaurentPolynomial.T (-1)) *
          (Dlin (pr.polynomialMap (LaurentPolynomial.T (-1))) *
            pr.polynomialMap (LaurentPolynomial.T 1)) := by
          rw [mul_assoc,
            mul_comm (pr.polynomialMap (LaurentPolynomial.T 1))
              (Dlin (pr.polynomialMap (LaurentPolynomial.T (-1))))]
      _ = 0 := by rw [← h]; simp
  have hsingle : ∀ k : ℤ, Dlin (pr.polynomialMap
      (AddMonoidAlgebra.single k (1 : Polynomial ℂ))) = 0 := by
    intro k
    rcases le_total 0 k with hk | hk
    · have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      have heq : AddMonoidAlgebra.single k (1 : Polynomial ℂ) =
          (LaurentPolynomial.T 1) ^ k.toNat := by
        rw [show (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial (Polynomial ℂ)) =
            AddMonoidAlgebra.single (1 : ℤ) (1 : Polynomial ℂ) from rfl,
          AddMonoidAlgebra.single_pow]
        simp [hcast]
      rw [heq, map_pow]
      exact hDpow _ _ hDa
    · have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have heq : AddMonoidAlgebra.single k (1 : Polynomial ℂ) =
          (LaurentPolynomial.T (-1)) ^ ((-k).toNat) := by
        rw [show (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial (Polynomial ℂ)) =
            AddMonoidAlgebra.single (-1 : ℤ) (1 : Polynomial ℂ) from rfl,
          AddMonoidAlgebra.single_pow]
        simp [hcast]
      rw [heq, map_pow]
      exact hDpow _ _ hainv
  have hsingleP : ∀ (k : ℤ) (p : Polynomial ℂ),
      Dlin (pr.polynomialMap (AddMonoidAlgebra.single k p)) = 0 := by
    intro k p
    induction p using Polynomial.induction_on with
    | C c =>
      have heq : AddMonoidAlgebra.single k (Polynomial.C c) =
          c • AddMonoidAlgebra.single k (1 : Polynomial ℂ) := by
        have hCc : (Polynomial.C c : Polynomial ℂ) = c • 1 := by
          rw [Polynomial.C_eq_algebraMap]
          exact Algebra.algebraMap_eq_smul_one c
        rw [hCc, ← AddMonoidAlgebra.smul_single]
      rw [heq, map_smul, map_smul, hsingle k, smul_zero]
    | add p q hp hq =>
      simp only [AddMonoidAlgebra.single_add, map_add, hp, hq, add_zero]
    | monomial n c ih =>
      have heq : AddMonoidAlgebra.single k (Polynomial.C c * Polynomial.X ^ (n + 1)) =
          AddMonoidAlgebra.single k (Polynomial.C c * Polynomial.X ^ n) *
            AddMonoidAlgebra.single 0 Polynomial.X := by
        rw [AddMonoidAlgebra.single_mul_single, add_zero, pow_succ, mul_assoc]
      rw [heq, map_mul, hleib, ih, LaurentPolynomial.single_eq_C, hDz]
      simp
  have hpoly : ∀ f : LaurentPolynomial (Polynomial ℂ),
      Dlin (pr.polynomialMap f) = 0 := by
    intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of k =>
      have hk : AddMonoidAlgebra.of (Polynomial ℂ) ℤ (Multiplicative.ofAdd k) =
          AddMonoidAlgebra.single k (1 : Polynomial ℂ) :=
        AddMonoidAlgebra.of_apply (Multiplicative.ofAdd k)
      rw [hk]
      exact hsingle k
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | smul r x hx =>
      have hsmul : r • x = LaurentPolynomial.C r * x := by
        rw [Algebra.smul_def]
        simp [LaurentPolynomial.algebraMap_apply]
      rw [hsmul, map_mul, hleib, hx, ← LaurentPolynomial.single_eq_C,
        hsingleP 0 r]
      simp
  have hzpoly_hom : ∀ (k' : ℤ) (j : ℕ),
      ((LaurentPolynomial.C Polynomial.X :
        LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j ≠ 0 →
      (j : ℤ) * 2 + k' * degA = 2 := by
    intro k' j hj
    by_cases hk0 : k' = 0
    · subst hk0
      rw [LaurentPolynomial.C_apply, if_pos rfl] at hj
      by_cases hj1 : j = 1
      · subst hj1
        norm_num
      · rw [Polynomial.coeff_X, if_neg (Ne.symm hj1)] at hj
        exact absurd rfl hj
    · rw [LaurentPolynomial.C_apply, if_neg hk0] at hj
      simp at hj
  have hzG : pr.polynomialMap (LaurentPolynomial.C Polynomial.X) ∈
      laur.2.2.2.1 2 := by
    rw [pr.polynomialMap_eq 2 ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩]
    exact (pr.degreeEquiv 2 _).2
  have hcoeff_z_hom : ∀ (w : ℤ) (g : laur.2.2.2.1 w) (j : ℕ) (k : ℤ),
      pr.coefficient j k (pr.polynomialMap (LaurentPolynomial.C Polynomial.X) *
        (g : laur.1)) =
        if j = 0 then 0 else pr.coefficient (j - 1) k (g : laur.1) := by
    intro w g j k
    set ξ := (pr.degreeEquiv w).symm g with hξdef
    have hξeq : (pr.degreeEquiv w ξ : laur.1) = (g : laur.1) := by
      rw [hξdef]
      exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _
      (k.toNat + 1) ((TauCeti.ModuleTower.quotients _ _).limπ (k.toNat + 1) ξ)
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, ∀ k' ∈
        (b : LaurentPolynomial (Polynomial ℂ)).coeff.support, k'.natAbs ≤ m₂ :=
      ⟨_, fun k' hk' => Finset.le_sup hk'⟩
    have hb_bound : ∀ k' : ℤ, k' < -(m₂ : ℤ) →
        (b : LaurentPolynomial (Polynomial ℂ)).coeff k' = 0 := by
      intro k' hk'
      rw [← Finsupp.notMem_support_iff]
      intro hmem
      have hle := hm₂ k' hmem
      omega
    have hprod := pr.product_truncation 2 w
      (TauCeti.ModuleTower.toLimQuotients _ _
        ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩) ξ
      (k.toNat + 1) 0 m₂
      ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩ b
      (by
        intro k' j hj
        rw [LaurentPolynomial.coeff_C_mul] at hj
        by_cases hj0 : j = 0
        · subst hj0
          simp at hj
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [Polynomial.coeff_X_mul] at hj
          have hb2 := b.2 k' j' hj
          push_cast
          linarith [hb2])
      (by
        rw [hξeq]
        exact pr.mul_mem 2 w (pr.degreeEquiv 2
          (TauCeti.ModuleTower.toLimQuotients _ _
            ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩)) g)
      (by
        intro k' hk'
        push_cast at hk'
        rw [LaurentPolynomial.C_apply, if_neg (ne_of_lt hk')])
      hb_bound
      (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)
      (by
        simp only [Nat.add_zero]
        rw [← TauCeti.ModuleTower.limπ_apply]
        exact hb.symm)
    have hcoeff_gen : ∀ (jj : ℕ) (u : ℤ) (y : laur.2.2.2.1 u) (f : _),
        ((jj : ℤ) * 2 + k * degA = u) →
        ((pr.degreeEquiv u).symm y).1 (k.toNat + 1) =
          TauCeti.ModuleTower.quotientsπ _ _ (k.toNat + 1) f →
        pr.coefficient jj k (y : laur.1) = (f.1.coeff k).coeff jj := by
      intro jj u y f hu hf
      subst hu
      have h := pr.coefficient_eq jj k ((pr.degreeEquiv _).symm y) f hf
      rwa [LinearEquiv.apply_symm_apply] at h
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      by_cases hw : w + 2 = ((0 : ℕ) : ℤ) * 2 + k * degA
      · have hco := hcoeff_gen 0 _ _ _
          (show ((0 : ℕ) : ℤ) * 2 + k * degA = 2 + w by
            push_cast at hw ⊢
            linarith) hprod
        change pr.coefficient 0 k (↑(pr.degreeEquiv 2
            (TauCeti.ModuleTower.toLimQuotients _ _
              ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩)) *
          ↑(pr.degreeEquiv w ξ)) = _ at hco
        rw [show (pr.degreeEquiv _
            (TauCeti.ModuleTower.toLimQuotients _ _
              ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩) : laur.1) =
            pr.polynomialMap (LaurentPolynomial.C Polynomial.X) from
          (pr.polynomialMap_eq 2 _).symm, hξeq] at hco
        rw [hco, LaurentPolynomial.coeff_C_mul]
        simp
      · have hzmem : pr.polynomialMap (LaurentPolynomial.C Polynomial.X) *
            (g : laur.1) ∈ laur.2.2.2.1 (2 + w) := by
          rw [pr.polynomialMap_eq 2
            ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩]
          exact pr.mul_mem 2 w _ g
        have hco := pr.coefficient_eq_zero 0 k (2 + w)
          ((pr.degreeEquiv (2 + w)).symm
            ⟨pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * (g : laur.1),
              hzmem⟩)
          (by
            intro h
            apply hw
            push_cast at h ⊢
            linarith)
        rwa [LinearEquiv.apply_symm_apply] at hco
    · rw [if_neg hj]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      by_cases hw : w = (j' : ℤ) * 2 + k * degA
      · subst hw
        have hco := hcoeff_gen (j' + 1) _ _ _
          (show ((j' + 1 : ℕ) : ℤ) * 2 + k * degA =
            2 + ((j' : ℤ) * 2 + k * degA) by
            push_cast
            ring) hprod
        change pr.coefficient (j' + 1) k (↑(pr.degreeEquiv 2
            (TauCeti.ModuleTower.toLimQuotients _ _
              ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩)) *
          ↑(pr.degreeEquiv _ ξ)) = _ at hco
        rw [show (pr.degreeEquiv _
              (TauCeti.ModuleTower.toLimQuotients _ _
                ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩) : laur.1) =
              pr.polynomialMap (LaurentPolynomial.C Polynomial.X) from
            (pr.polynomialMap_eq 2 _).symm, hξeq] at hco
        have hco2 := pr.coefficient_eq j' k ξ b (by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact hb.symm)
        rw [LinearEquiv.apply_symm_apply] at hco2
        show pr.coefficient (j' + 1) k (pr.polynomialMap
            (LaurentPolynomial.C Polynomial.X) * (g : laur.1)) =
          pr.coefficient j' k (g : laur.1)
        rw [hco, hco2, LaurentPolynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      · have hne1 : (2 : ℤ) + w ≠ ((j' + 1 : ℕ) : ℤ) * 2 + k * degA := by
          intro h
          apply hw
          push_cast at h ⊢
          linarith
        have hzmem : pr.polynomialMap (LaurentPolynomial.C Polynomial.X) *
            (g : laur.1) ∈ laur.2.2.2.1 (2 + w) := by
          rw [pr.polynomialMap_eq 2
            ⟨LaurentPolynomial.C Polynomial.X, hzpoly_hom⟩]
          exact pr.mul_mem 2 w _ g
        have hco1 := pr.coefficient_eq_zero (j' + 1) k (2 + w)
          ((pr.degreeEquiv (2 + w)).symm
            ⟨pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * (g : laur.1),
              hzmem⟩) hne1
        rw [LinearEquiv.apply_symm_apply] at hco1
        have hco2 := pr.coefficient_eq_zero j' k w ξ (by
          intro h
          apply hw
          push_cast at h
          exact h)
        rw [hξeq] at hco2
        show pr.coefficient (j' + 1) k (pr.polynomialMap
            (LaurentPolynomial.C Polynomial.X) * (g : laur.1)) =
          pr.coefficient j' k (g : laur.1)
        rw [hco1, hco2]
  have hcoeff_z : ∀ (j : ℕ) (k : ℤ) (t : laur.1),
      pr.coefficient j k (pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * t) =
        if j = 0 then 0 else pr.coefficient (j - 1) k t := by
    intro j k t
    obtain ⟨c, rfl⟩ := pr.isInternal.2 t
    induction c using DirectSum.induction_on with
    | zero => simp
    | of w g =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact hcoeff_z_hom w g j k
    | add x y hx hy =>
      by_cases hj : j = 0
      · subst hj
        simp [hx, hy, map_add, mul_add]
      · simp [hj, hx, hy, map_add, mul_add]
  -- Coefficientwise division by `X` on Laurent polynomials, as a linear map.
  let divA : LaurentPolynomial (Polynomial ℂ) →ₗ[ℂ]
      LaurentPolynomial (Polynomial ℂ) :=
    { toFun := fun f => AddMonoidAlgebra.map Polynomial.divX_hom f
      map_add' := fun f g => AddMonoidAlgebra.map_add _ f g
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply]
        apply LaurentPolynomial.ext
        intro k
        have h := Polynomial.iterate_divX_smul (R := ℂ) 1 r (f.coeff k)
        simp only [Function.iterate_one] at h
        simpa [AddMonoidAlgebra.coeff_map, AddMonoidAlgebra.coeff_smul,
          Polynomial.divX_hom_toFun] using h }
  have hdivA : ∀ (f : LaurentPolynomial (Polynomial ℂ)) (k : ℤ),
      (divA f).coeff k = Polynomial.divX (f.coeff k) := by
    intro f k
    show (AddMonoidAlgebra.map Polynomial.divX_hom f).coeff k =
      Polynomial.divX (f.coeff k)
    simp [Polynomial.divX_hom_toFun]
  -- Dividing a homogeneous element by `z`: the coefficients shift down by one.
  have hex : ∀ (w : ℤ) (g : laur.2.2.2.1 w),
      ∃ y : laur.2.2.2.1 (w - 2), ∀ (j : ℕ) (k : ℤ), 0 < j →
        pr.coefficient j k (g : laur.1) = pr.coefficient (j - 1) k (y : laur.1) := by
    intro w g
    refine ⟨pr.degreeEquiv (w - 2)
      (TauCeti.ModuleTower.limQuotientsMap _ _
        (LinearMap.codRestrict _
          (divA.comp (Submodule.subtype _))
          (by
            intro x
            show ∀ (k : ℤ) (j : ℕ), ((divA x.1).coeff k).coeff j ≠ 0 →
              (j : ℤ) * 2 + k * degA = w - 2
            intro k j hj
            rw [hdivA, Polynomial.coeff_divX] at hj
            have hx := x.2 k (j + 1) hj
            push_cast at hx ⊢
            linarith))
        (fun n => ⟨n, by
            intro x hx k hk
            have hx0 : x.1.coeff k = 0 := hx k hk
            show (divA x.1).coeff k = 0
            rw [hdivA, hx0]
            simp⟩)
        ((pr.degreeEquiv w).symm g)), ?_⟩
    intro j k hj
    by_cases hw : w = (j : ℤ) * 2 + k * degA
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      subst hw
      obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _
        (k.toNat + 1) ((TauCeti.ModuleTower.quotients _ _).limπ (k.toNat + 1)
          ((pr.degreeEquiv _).symm g))
      have hg_eq : pr.coefficient (j' + 1) k (g : laur.1) =
          (b.1.coeff k).coeff (j' + 1) := by
        have h := pr.coefficient_eq (j' + 1) k ((pr.degreeEquiv _).symm g) b (by
          rw [← TauCeti.ModuleTower.limπ_apply]; exact hb.symm)
        rwa [LinearEquiv.apply_symm_apply] at h
      rw [hg_eq]
      have hcoeff_of_rep : ∀ (u : ℤ) (y : laur.2.2.2.1 u) (f : _),
          ((j' : ℤ) * 2 + k * degA = u) →
          ((pr.degreeEquiv u).symm y).1 (k.toNat + 1) =
            TauCeti.ModuleTower.quotientsπ _ _ (k.toNat + 1) f →
          pr.coefficient j' k (y : laur.1) = (f.1.coeff k).coeff j' := by
        intro u y f hu hf
        subst hu
        have h := pr.coefficient_eq j' k ((pr.degreeEquiv _).symm y) f hf
        rwa [LinearEquiv.apply_symm_apply] at h
      refine Eq.trans ?_ (hcoeff_of_rep _ _
        ((LinearMap.codRestrict _
          (divA.comp (Submodule.subtype _))
          (by
            intro x
            show ∀ (k' : ℤ) (j : ℕ), ((divA x.1).coeff k').coeff j ≠ 0 →
              (j : ℤ) * 2 + k' * degA =
                ((j' + 1 : ℕ) : ℤ) * 2 + k * degA - 2
            intro k' j hj
            rw [hdivA, Polynomial.coeff_divX] at hj
            have hx := x.2 k' (j + 1) hj
            push_cast at hx ⊢
            linarith)) b) ?_ ?_).symm
      · show (b.1.coeff k).coeff (j' + 1) =
          ((divA b.1).coeff k).coeff j'
        rw [hdivA, Polynomial.coeff_divX]
      · push_cast
        ring
      · rw [LinearEquiv.symm_apply_apply, ← TauCeti.ModuleTower.limπ_apply]
        apply TauCeti.ModuleTower.limπ_limQuotientsMap _ _ _ _ _ hb
        intro x hx k' hk'
        have hx0 : x.1.coeff k' = 0 := hx k' hk'
        show (divA x.1).coeff k' = 0
        rw [hdivA, hx0]
        simp
    · have hg0 : pr.coefficient j k (g : laur.1) = 0 := by
        have h := pr.coefficient_eq_zero j k w ((pr.degreeEquiv w).symm g) hw
        rwa [LinearEquiv.apply_symm_apply] at h
      rw [hg0]
      refine (pr.coefficient_eq_zero (j - 1) k (w - 2) _ ?_).symm
      intro h
      apply hw
      have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
      rw [hj1] at h
      linarith
  -- Hence a homogeneous element is its z-free remainder plus `z` times a homogeneous one.
  have hdiv : ∀ (w : ℤ) (g : laur.2.2.2.1 w),
      ∃ (y : laur.2.2.2.1 (w - 2)) (r : laur.2.2.2.1 w),
        (g : laur.1) = (r : laur.1) +
          pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * (y : laur.1) ∧
        ∀ (j : ℕ) (k : ℤ), 0 < j → pr.coefficient j k (r : laur.1) = 0 := by
    intro w g
    obtain ⟨y, hy⟩ := hex w g
    have hzmem : pr.polynomialMap (LaurentPolynomial.C Polynomial.X) *
        (y : laur.1) ∈ laur.2.2.2.1 w := by
      have h := pr.mul_mem 2 (w - 2) ⟨pr.polynomialMap
        (LaurentPolynomial.C Polynomial.X), hzG⟩ y
      rwa [show (2 : ℤ) + (w - 2) = w by ring] at h
    refine ⟨y, ⟨(g : laur.1) - pr.polynomialMap (LaurentPolynomial.C Polynomial.X) *
      (y : laur.1), sub_mem g.2 hzmem⟩, by simp, ?_⟩
    intro j k hj
    show pr.coefficient j k ((g : laur.1) - pr.polynomialMap
      (LaurentPolynomial.C Polynomial.X) * (y : laur.1)) = 0
    rw [map_sub, hcoeff_z, if_neg (by omega : j ≠ 0), hy j k hj, sub_self]
  -- A z-free homogeneous element is a scalar multiple of a power of `a`, hence killed.
  have hDzfree : ∀ (w : ℤ) (r : laur.2.2.2.1 w),
      (∀ (j : ℕ) (k : ℤ), 0 < j → pr.coefficient j k (r : laur.1) = 0) →
      Dlin (r : laur.1) = 0 := by
    intro w r hr
    by_cases hw : ∃ k : ℤ, w = k * degA
    · obtain ⟨k0, hk0⟩ := hw
      have hfT : ∀ (k : ℤ) (j : ℕ),
          ((LaurentPolynomial.T k0 : LaurentPolynomial (Polynomial ℂ)).coeff k).coeff j ≠ 0 →
          (j : ℤ) * 2 + k * degA = w := by
        intro k j hj
        rw [show LaurentPolynomial.T k0 =
          AddMonoidAlgebra.single k0 (1 : Polynomial ℂ) from rfl] at hj
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hj
        by_cases hk : k = k0
        · subst hk
          rw [if_pos rfl, Polynomial.coeff_one] at hj
          have hj0 : j = 0 := by
            by_contra hne
            exact hj (if_neg hne)
          subst hj0
          simp [hk0]
        · rw [if_neg (Ne.symm hk)] at hj
          simp at hj
      have hmemT : pr.polynomialMap (LaurentPolynomial.T k0) ∈
          laur.2.2.2.1 w := by
        rw [pr.polynomialMap_eq w ⟨LaurentPolynomial.T k0, hfT⟩]
        exact (pr.degreeEquiv w _).2
      set c := pr.coefficient 0 k0 (r : laur.1) with hcdef
      have hreq : (r : laur.1) =
          c • pr.polynomialMap (LaurentPolynomial.T k0) := by
        have hzero := pr.eq_zero_of_mem_of_coefficient w
          ⟨(r : laur.1) - c • pr.polynomialMap (LaurentPolynomial.T k0),
            sub_mem r.2 ((laur.2.2.2.1 w).smul_mem c hmemT)⟩ (by
          intro j k
          rw [map_sub, map_smul, pr.coefficient_polynomialMap_of_homogeneous
            w (LaurentPolynomial.T k0) hfT j k,
            show LaurentPolynomial.T k0 =
              AddMonoidAlgebra.single k0 (1 : Polynomial ℂ) from rfl]
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            smul_eq_mul]
          by_cases hj : j = 0
          · subst hj
            by_cases hk : k = k0
            · subst hk
              simp [hcdef]
            · have hne : w ≠ ((0 : ℕ) : ℤ) * 2 + k * degA := by
                simp only [Nat.cast_zero, zero_mul, zero_add]
                intro h
                apply hk
                have h2 : k * degA = k0 * degA := by rw [← h, ← hk0]
                exact mul_right_cancel₀ (ne_of_lt hdegA) h2
              have hr0 : pr.coefficient 0 k (r : laur.1) = 0 := by
                have h := pr.coefficient_eq_zero 0 k w
                  ((pr.degreeEquiv w).symm r) hne
                rwa [LinearEquiv.apply_symm_apply] at h
              simp [hr0, Ne.symm hk]
          · have hj0 : ((1 : Polynomial ℂ)).coeff j = 0 := by
              rw [Polynomial.coeff_one, if_neg hj]
            by_cases hk : k = k0
            · subst hk
              simp [hr j k (by omega : 0 < j), hj0]
            · simp [hr j k (by omega : 0 < j), Ne.symm hk])
        have hval := congrArg Subtype.val hzero
        simp only [Submodule.coe_sub, Submodule.coe_zero] at hval
        exact sub_eq_zero.mp hval
      rw [hreq, map_smul, show LaurentPolynomial.T k0 =
        AddMonoidAlgebra.single k0 (1 : Polynomial ℂ) from rfl, hsingle k0,
        smul_zero]
    · have hall : ∀ (j : ℕ) (k : ℤ), pr.coefficient j k (r : laur.1) = 0 := by
        intro j k
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hne : w ≠ ((0 : ℕ) : ℤ) * 2 + k * degA := by
            simp only [Nat.cast_zero, zero_mul, zero_add]
            exact fun h => hw ⟨k, h⟩
          have h := pr.coefficient_eq_zero 0 k w ((pr.degreeEquiv w).symm r) hne
          rwa [LinearEquiv.apply_symm_apply] at h
        · exact hr j k hj
      have hr0 : r = 0 := pr.eq_zero_of_mem_of_coefficient w r hall
      rw [hr0]
      simp
  -- Coefficients of `Dlin` on homogeneous elements vanish, by induction on the z-exponent.
  have key : ∀ (J : ℕ) (w : ℤ) (g : laur.2.2.2.1 w) (k : ℤ),
      pr.coefficient J k (Dlin (g : laur.1)) = 0 := by
    intro J
    induction J with
    | zero =>
      intro w g k
      obtain ⟨y, r, hr_eq, hr_free⟩ := hdiv w g
      have hDg : Dlin (g : laur.1) =
          pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * Dlin (y : laur.1) := by
        rw [hr_eq, map_add, hDzfree w r hr_free, hleib, hDz]
        simp
      rw [hDg, hcoeff_z, if_pos rfl]
    | succ J ih =>
      intro w g k
      obtain ⟨y, r, hr_eq, hr_free⟩ := hdiv w g
      have hDg : Dlin (g : laur.1) =
          pr.polynomialMap (LaurentPolynomial.C Polynomial.X) * Dlin (y : laur.1) := by
        rw [hr_eq, map_add, hDzfree w r hr_free, hleib, hDz]
        simp
      rw [hDg, hcoeff_z, if_neg (Nat.succ_ne_zero J)]
      exact ih (w - 2) y k
  intro s
  obtain ⟨c, rfl⟩ := pr.isInternal.2 s
  induction c using DirectSum.induction_on with
  | zero => simp
  | of w g =>
    rw [DirectSum.coeAddMonoidHom_of]
    exact pr.eq_zero_of_coefficient _ (fun j k => key j w g k)
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end HodgeAtoms
