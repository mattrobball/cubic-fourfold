module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_polynomial_control.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_completion_eventual_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.eventual_projection_homogeneous_off_grade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_polynomial_tensor_grade
public import Mathlib.Algebra.Polynomial.Basis

public section

open scoped BigOperators TensorProduct
open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Transport of an eventual degreewise projection from a polynomial cone
completion to a presented Laurent cone completion along the raw Laurent
substitution. The target terms are the Laurent tensors obtained from the
polynomial basis tensors: the scalar factor `laur.polynomialMap` of
`C (X ^ k) * T (ν c)`, the curve basis vector at `π c`, and the same bulk
basis vector, with the same coefficients and signs. Components off the
input grade vanish whenever the coefficients vanish off the polynomial
grade. -/
theorem centerLaurentTransport
    (R : Type) [CommRing R] (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔
      ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (Msrc : Type) [AddCommMonoid Msrc] (degSrc : Msrc →+ ℤ) (wtSrc : Msrc →+ ℝ)
    (Mtgt : Type) [AddCommMonoid Mtgt] (degTgt : Mtgt →+ ℤ) (wtTgt : Mtgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly Msrc degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS Mtgt degTgt wtTgt d)
    (π : Msrc →+ Mtgt) (ν : Msrc →+ ℤ)
    (hdeg : ∀ c : Msrc, degTgt (π c) + ν c * degA = degSrc c)
    (hweight : ∀ c : Msrc, wtSrc c = wtTgt (π c))
    {A : Type} [Ring A] {I : Type}
    (k : I → ℕ) (c : I → Msrc)
    (b : I → ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (sgn : I → ℤˣ) (a : A → I → R)
    (F1 : A →+* degreewiseBulkCoordinateCompletion src.quotData)
    (hF1 : EventualDegreewiseProjection src.quotData id
      (fun x i => a x i • (sgn i •
        (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i)))) F1)
    (T : AlgCat R) (hT : tgt.algebra = T) :
    ∃ F : A →+* T,
      EventualDegreewiseProjection tgt.quotData
          (fun y => (hT.symm.trans tgt.algebra_eq) ▸ y)
        (fun x i => a x i • (sgn i •
          ((laur.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ k i) *
                LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
            AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i))) F ∧
      (∀ (x : A) (w : ℤ),
        (∀ i, (k i : ℤ) * degZ + degSrc (c i) +
            (CountableSuperPolynomialAlgebra.monomialBidegree d (b i)).1 ≠ w →
          a x i = 0) →
        ∀ v : ℤ, v ≠ w →
          degreewiseCompletionComponent tgt.quotData
            ((hT.symm.trans tgt.algebra_eq) ▸ F x) v = 0) := by
  classical
  let Bulk := TensorProduct R
    (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
    (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))
  let φmap : ((Polynomial R ⊗[R] AddMonoidAlgebra R Msrc) ⊗[R] Bulk) →ₐ[R]
      ((S ⊗[R] AddMonoidAlgebra R Mtgt) ⊗[R] Bulk) :=
    (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map laur.polynomialMap
        (AlgHom.id R (AddMonoidAlgebra R Mtgt)))
      (AlgHom.id R Bulk)).comp (coneToLaurentPolyMap R π ν Bulk)
  obtain ⟨hgraded, _hcoeff, hfilt⟩ := coneToLaurentPolynomialControlMap_laws
    R degZ degA S GS laur d GPoly hGPoly Msrc degSrc wtSrc Mtgt degTgt wtTgt
    src tgt π ν hdeg
  have hgraded' : ∀ (w : ℤ) (p : src.grading w), φmap p.1 ∈ tgt.grading w :=
    hgraded
  obtain ⟨G, hGscalar, hGmul, hGfilt, hGhomog⟩ := cofinalGradedCompletionMap
    φmap src.quotData tgt.quotData hgraded'
    (fun w N => ⟨N, fun p hp => hfilt hweight N p.1 hp⟩)
  have hTrans := cofinalCompletionEventualTransport src.quotData tgt.quotData
    φmap hgraded' G hGscalar hGmul hGfilt hGhomog F1 _ hF1
  have hX : ∀ i : I, Polynomial.basisMonomials R (k i) =
      Polynomial.X ^ (k i) := fun i =>
    (congrFun (Polynomial.coe_basisMonomials R) (k i)).trans
      (Polynomial.monomial_one_right_eq_X_pow (k i))
  have hc : ∀ i : I, AddMonoidAlgebra.basis Msrc R (c i) =
      AddMonoidAlgebra.single (c i) (1 : R) := fun i =>
    AddMonoidAlgebra.basis_apply R (c i)
  have hbasis : ∀ i : I,
      φmap (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i))
        = ((laur.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ k i) *
                LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
            AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i) := by
    intro i
    rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
      hX i, hc i]
    show ((Algebra.TensorProduct.map
          (Algebra.TensorProduct.map laur.polynomialMap
            (AlgHom.id R (AddMonoidAlgebra R Mtgt)))
          (AlgHom.id R Bulk)).comp (coneToLaurentPolyMap R π ν Bulk))
        (((Polynomial.X ^ k i) ⊗ₜ[R] AddMonoidAlgebra.single (c i) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i)) = _
    rw [AlgHom.comp_apply, coneToLaurentPolyMap_tmul_single]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have htermsEq : (fun x i => φmap (a x i • (sgn i •
        (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i))))) =
      (fun x i => a x i • (sgn i •
          ((laur.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ k i) *
                LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
            AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i))) := by
    funext x i
    simp only [Units.smul_def, map_smul, map_zsmul, hbasis i]
  have hTrans2 : EventualDegreewiseProjection tgt.quotData id
      (fun x i => a x i • (sgn i •
          ((laur.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ k i) *
                LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
            AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i)))
      ((degreewiseCompletionAlgHom src.quotData tgt.quotData G
        hGscalar hGmul).hom.toRingHom.comp F1) :=
    htermsEq ▸ hTrans
  obtain ⟨F, hFev, _huniq⟩ := existsUnique_eventualDegreewiseProjection
    tgt.quotData T (tgt.algebra_eq.symm.trans hT) _ ⟨_, hTrans2⟩
  refine ⟨F, hFev, ?_⟩
  intro x w hvan v hv
  have hsgn : ∀ (u : ℤˣ) (y : (Polynomial R ⊗[R] AddMonoidAlgebra R Msrc) ⊗[R] Bulk)
      (w : ℤ), y ∈ src.grading w → u • y ∈ src.grading w := by
    intro u y w hy
    have heq : u • y = (((u : ℤ) : R)) • y := by
      rw [Units.smul_def]
      exact (Int.cast_smul_eq_zsmul R (u : ℤ) y).symm
    rw [heq]
    exact Submodule.smul_mem _ _ hy
  refine eventualProjectionHomogeneousOffGrade tgt.quotData _ _ F hFev x w ?_ v hv
  intro i
  by_cases hai : a x i = 0
  · show a x i • (sgn i •
        ((laur.polynomialMap
            (LaurentPolynomial.C (Polynomial.X ^ k i) *
              LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
          AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
        ((MvPolynomial.basisMonomials
            {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
          (Finsupp.basisSingleOne (R := R)
            (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          (b i)) ∈ tgt.grading w
    rw [hai, zero_smul]
    exact Submodule.zero_mem _
  · have hdegi : (k i : ℤ) * degZ + degSrc (c i) +
        (CountableSuperPolynomialAlgebra.monomialBidegree d (b i)).1 = w := by
      by_contra hne
      exact hai (hvan i hne)
    have hmem_src : a x i • (sgn i •
        (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i))) ∈ src.grading w := by
      rw [← hdegi]
      refine Submodule.smul_mem _ _ (hsgn (sgn i) _ _
        ?_)
      rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
        hX i, hc i]
      exact centerLaurentPolynomialTensorGrade R degZ GPoly hGPoly Msrc degSrc
        wtSrc d src (k i) (c i) (b i)
    have hmem_tgt := hgraded' w ⟨a x i • (sgn i •
        (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i))), hmem_src⟩
    have heq : φmap (a x i • (sgn i •
        (((Polynomial.basisMonomials R).tensorProduct
            (AddMonoidAlgebra.basis Msrc R)).tensorProduct
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          ((k i, c i), b i))))
        = a x i • (sgn i •
          ((laur.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ k i) *
                LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
            AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials
              {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
            (Finsupp.basisSingleOne (R := R)
              (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (b i)) :=
      congrFun (congrFun htermsEq x) i
    show a x i • (sgn i •
        ((laur.polynomialMap
            (LaurentPolynomial.C (Polynomial.X ^ k i) *
              LaurentPolynomial.T (ν (c i)))) ⊗ₜ[R]
          AddMonoidAlgebra.single (π (c i)) (1 : R)) ⊗ₜ[R]
        ((MvPolynomial.basisMonomials
            {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
          (Finsupp.basisSingleOne (R := R)
            (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
          (b i)) ∈ tgt.grading w
    rw [← heq]
    exact hmem_tgt

end HodgeAtoms
