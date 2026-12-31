module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- For a bundle of constant rank `r`, the genus-zero index rank is `r` plus the pairing of its
integral first Chern class with the curve class. -/
theorem genusZeroIndexRank_fixedRank (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    {r : ℕ} (V : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    letI : SecondCountableTopology (ComplexPoint Y) :=
      letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
      ComplexPoint.secondCountableTopology Y
    genusZeroIndexRank Y d V.obj β = (r : ℤ) +
      ((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (algebraicVectorBundleFirstChernClass Y d r V))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2 β) := by
  obtain ⟨V, hV⟩ := V
  have h : V.rank (genericPoint Y.left) = r :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).1 hV _
  subst h
  rfl

/-- Unfolding equation for `genusZeroIndexRank`: the integer `rank V + c₁(V)·β`, the rank of
`V` at the generic point plus the integral Kronecker pairing of the first Chern class of `V`
with `β`. -/
theorem genusZeroIndexRank_apply (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [SecondCountableTopology (ComplexPoint Y)]
    (V : FiniteLocallyFreeSheaf Y.left)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    genusZeroIndexRank Y d V β =
      (FiniteLocallyFreeSheaf.rank V (genericPoint Y.left) : ℤ) +
        ((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicVectorBundleFirstChernClass Y d
              (FiniteLocallyFreeSheaf.rank V (genericPoint Y.left))
              ⟨V, isConstantRank_rank_genericPoint V⟩))).hom
          (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2 β) := by
  rfl

end HodgeAtoms
