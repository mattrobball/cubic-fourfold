module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import all HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Unfolding equation: the complex first Chern class is the integral TauCeti line
first Chern class, changed along `ℤ → ℂ` and identified with plain `ℂ` coefficients. -/
theorem algebraicLineBundleComplexFirstChern_eq
    (Y : Over S) (L : InvertibleSheaf Y.left) :
    algebraicLineBundleComplexFirstChern Y L =
      singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
          (TauCeti.lineFirstChernClass ℂ
            (topologicalLineBundleOnPoints Y L.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
            (Module.finrank_self ℂ))) := by
  rfl

end HodgeAtoms
