module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The integer `rank V + c₁(V)·β`, where `c₁(V)` is the integral first Chern class of the
determinant of `V` in the singular cohomology of the complex points of `Y`, paired with `β` by
the integral Kronecker pairing. The base `Spec ℂ` supplies those complex points. This is only
the integer formula; its identification with a pushforward rank on a stack of stable maps is
stated separately under universal-curve hypotheses. -/
@[blueprint "genus_zero_index_rank"]
noncomputable def genusZeroIndexRank (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    (V : FiniteLocallyFreeSheaf Y.left) :
    AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y) → ℤ :=
  letI : SecondCountableTopology (ComplexPoint Y) :=
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
    ComplexPoint.secondCountableTopology Y
  let r := V.rank (genericPoint Y.left)
  let c := algebraicVectorBundleFirstChernClass Y d r
    ⟨V, isConstantRank_rank_genericPoint V⟩
  let T := TopCat.of (ComplexPoint Y)
  fun β => (r : ℤ) +
    ((T.singularKronecker ℤ 2 ((cochainModelComparison ℤ T 2).hom c)).hom.toAddMonoidHom.comp
      (HodgeAtoms.IntegralKronecker.homologyComparison T 2).toAddMonoidHom) β

end HodgeAtoms
