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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.L
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.L

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical















scoped instance hιL_over (m n : ℕ) : (ιL m n).IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
  change ιL m n ≫ pullback.fst _ _ ≫ (P (m + 1)).hom = pullback.fst _ _ ≫ (P m).hom
  dsimp only [ιL]
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, hHypOver]⟩


scoped instance hιL_closed (m n : ℕ) : IsClosedImmersion (ιL m n) := by
  have hpb : IsPullback (ιL m n) (pullback.fst (P m).hom (P n).hom)
      (pullback.fst (P (m + 1)).hom (P n).hom) (hyp m) := by
    have hOuter : IsPullback (ιL m n ≫ pullback.snd (P (m + 1)).hom (P n).hom)
        (pullback.fst (P m).hom (P n).hom) (P n).hom (hyp m ≫ (P (m + 1)).hom) := by
      dsimp only [ιL]
      rw [pullback.lift_snd, hHypOver]
      exact (IsPullback.of_hasPullback (P m).hom (P n).hom).flip
    exact IsPullback.of_right hOuter (by dsimp only [ιL]; exact pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (P (m + 1)).hom (P n).hom).flip
  exact MorphismProperty.of_isPullback hpb.flip (hHypClosed m)














end BidegProj
end
end HodgeAtoms
end
