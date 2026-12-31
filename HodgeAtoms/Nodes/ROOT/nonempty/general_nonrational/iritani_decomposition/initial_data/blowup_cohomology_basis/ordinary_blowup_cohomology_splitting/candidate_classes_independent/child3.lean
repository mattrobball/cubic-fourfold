module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.exceptional_hyperplane_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- First Chern class of the exceptional hyperplane bundle `O_D(1)`.

Let `X` be a scheme in universe 0 over `Spec ℂ`, smooth of relative dimension
`n` over `ℂ`, and let the center, cut out by an ideal sheaf `I` on `X`, be
smooth of relative dimension `n - r` over `ℂ`, with `r ≤ n`. Let `D` be the
exceptional divisor of the blow-up of `X` along `I`. In addition to smoothness,
assume that `D(ℂ)` is Hausdorff and second-countable: smoothness alone gives
neither, and these conditions are required by the algebraic first Chern class
construction applied to `D`. The exceptional ideal is effective Cartier, its
ideal sheaf is `O(-D)`, and the dual is `O(D)`. Pulling `O(D)` back along
`D ↪ X̃` and dualizing gives `O_D(1)`. The result is the complex-coefficient
image, in degree-two singular cohomology with complex coefficients of `D(ℂ)`,
of the algebraic first Chern class of that invertible sheaf on `D(ℂ)`. The
specialization to `ℂ` and to universe 0 is essential: the output is complex
singular cohomology of complex points, via `complexIntegralClass`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3"]
def ordinaryExceptionalHyperplaneClass
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] (I : X.IdealSheafData)
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)] (hrn : r ≤ n)
    (hT2 : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSC : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    (TopCat.of (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
  complexIntegralClass (TopCat.of (ComplexPoint
    (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) 2
    (exceptionalHyperplaneIntegralClass fX n r I hrn hT2 hSC)

end HodgeAtoms
