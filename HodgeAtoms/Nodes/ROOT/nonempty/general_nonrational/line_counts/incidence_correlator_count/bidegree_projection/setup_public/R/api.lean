module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.R
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.R

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical
















scoped instance hιR_over (m n : ℕ) : (ιR m n).IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
  change ιR m n ≫ pullback.fst _ _ ≫ (P m).hom = pullback.fst _ _ ≫ (P m).hom
  dsimp only [ιR]
  rw [← Category.assoc, pullback.lift_fst]⟩


scoped instance hιR_closed (m n : ℕ) : IsClosedImmersion (ιR m n) := by
  have hpb : IsPullback (ιR m n) (pullback.snd (P m).hom (P n).hom)
      (pullback.snd (P m).hom (P (n + 1)).hom) (hyp n) := by
    have hOuter : IsPullback (ιR m n ≫ pullback.fst (P m).hom (P (n + 1)).hom)
        (pullback.snd (P m).hom (P n).hom) (P m).hom (hyp n ≫ (P (n + 1)).hom) := by
      dsimp only [ιR]
      rw [pullback.lift_fst, hHypOver]
      exact IsPullback.of_hasPullback (P m).hom (P n).hom
    exact IsPullback.of_right hOuter (by dsimp only [ιR]; exact pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (P m).hom (P (n + 1)).hom)
  exact MorphismProperty.of_isPullback hpb.flip (hHypClosed n)













end BidegProj
end
end HodgeAtoms
end
