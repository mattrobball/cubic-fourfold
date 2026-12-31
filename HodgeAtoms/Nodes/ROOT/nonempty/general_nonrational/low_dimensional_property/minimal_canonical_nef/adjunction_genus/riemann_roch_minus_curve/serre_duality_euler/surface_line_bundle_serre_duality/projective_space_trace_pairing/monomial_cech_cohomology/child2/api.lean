module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The top-degree value of the Čech monomial basis family at an all-negative exponent
vector is the image, under the Čech-to-derived homology isomorphism for the standard
coordinate cover, of the homology class of the corresponding monomial cocycle. -/
theorem cechMonomialBasisFamily_top_apply (N : ℕ) (k : ℤ)
    (a : {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let F := Proj.twistingSheaf A k
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let C : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    ∀ (hAff : ∀ s : Finset (Fin (N + 1)), s.Nonempty → IsAffineOpen (s.inf U))
      (hCov : ⨆ i, U i = ⊤)
      (hQ : F.IsQuasicoherent)
      (hCoc : ∀ a, ((cechMonomialCochains N k).2 a) ≫ C.d N (N + 1) = 0),
      (cechMonomialBasisFamily N k).2 a =
        (@AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology
          _ _ U hAff hCov F hQ N).hom
          ((C.liftCycles' ((cechMonomialCochains N k).2 a) (N + 1) rfl (hCoc a) ≫
            C.homologyπ N).hom (1 : ℂ)) := by
  intro A F U P C hAff hCov hQ hCoc
  rfl

/-- The degree-zero value of the Čech monomial basis family at a nonnegative exponent
vector is the image, under the Čech-to-derived homology isomorphism for the standard
coordinate cover, of the homology class of the corresponding monomial `0`-cocycle. -/
theorem cechMonomialBasisFamily_zero_apply (N : ℕ) (k : ℤ)
    (a : {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let F := Proj.twistingSheaf A k
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let C : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    ∀ (hAff : ∀ s : Finset (Fin (N + 1)), s.Nonempty → IsAffineOpen (s.inf U))
      (hCov : ⨆ i, U i = ⊤)
      (hQ : F.IsQuasicoherent)
      (hCoc : ∀ a, ((cechMonomialCochains N k).1 a) ≫ C.d 0 1 = 0),
      (cechMonomialBasisFamily N k).1 a =
        (@AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology
          _ _ U hAff hCov F hQ 0).hom
          ((C.liftCycles' ((cechMonomialCochains N k).1 a) 1 rfl (hCoc a) ≫
            C.homologyπ 0).hom (1 : ℂ)) := by
  intro A F U P C hAff hCov hQ hCoc
  rfl

end HodgeAtoms
