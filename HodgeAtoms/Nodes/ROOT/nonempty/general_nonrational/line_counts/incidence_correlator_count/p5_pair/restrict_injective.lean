module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.open_restriction
public import TauCeti.AlgebraicGeometry.Chow.Localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.unit_trivialization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair_public.p5Pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! Open restriction from `ℙ⁵ × ℙ⁵` to the off-diagonal open is injective on rational 6-cycle
classes, since the diagonal has dimension `5 < 6`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restriction of rational Chow classes of dimension 6 from `ℙ⁵_ℂ ×_ℂ ℙ⁵_ℂ` to the off-diagonal
open `(ℙ⁵ × ℙ⁵) ∖ Δ` is injective: the complement is the diagonal, of dimension `5 < 6`. -/
@[blueprint "incidence_correlator_count_p5_off_diagonal_restrict_injective"]
lemma p5OffDiagonal_restrict_injective :
    Function.Injective (LinearMap.lTensor ℚ
      (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ p5OffDiagonal.ι (n := (6 : ℤ))).toIntLinearMap) := by
  haveI : IsLocallyNoetherian P5 := LocallyOfFiniteType.isLocallyNoetherian P5.toBase
  have hRange : Set.range p5Diagonal = (Set.range p5OffDiagonal.ι)ᶜ := by
    rw [Scheme.Opens.range_ι]
    exact (compl_compl _).symm
  have hDimP5 : topologicalKrullDim P5 < (6 : WithBot ℕ∞) := by
    haveI : SmoothOfRelativeDimension 5 P5.toBase := projective_space_smooth_relative_dimension 5
    haveI : Smooth P5.toBase := SmoothOfRelativeDimension.smooth 5 P5.toBase
    haveI : IsIntegral P5 := by
      haveI : IsReduced P5 := isReduced_of_smooth P5.toBase
      haveI : IrreducibleSpace (standardProjectiveO1 5).1.left := by
        haveI := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 5).1
        exact (inferInstance : IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ)))
      haveI : IrreducibleSpace P5 :=
        (standardProjectiveComparison 5).hom.homeomorph.irreducibleSpace_iff.mp inferInstance
      exact isIntegral_of_irreducibleSpace_of_isReduced P5
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    have h5 : Order.krullDim P5 = (5 : WithBot ℕ∞) :=
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (X := P5) (f := P5.toBase) (d := 5)
    rw [h5]
    exact WithBot.coe_lt_coe.mpr (by norm_num)
  exact (IncidenceChowClass.open_restrict_injective_of_dim_lt p5Diagonal p5OffDiagonal.ι hRange 6
    hDimP5).2

end HodgeAtoms.LineIncidence

end

end
