module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- The graded Novikov subalgebra with coefficients in `R` on the effective numerical curve
classes of a proper scheme smooth of relative dimension `N`, with tangent first-Chern
grading and ample energy. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring"]
noncomputable def novikovRing
    (R : Type*) [CommRing R] {k : Type u} [Field k]
    (Y : Over (Spec (.of k))) [IsProper Y.hom]
    (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (_hA : HodgeAtoms.IsAmple Y.left A) :
    Subalgebra R (TauCeti.NovikovSeries R (effectiveNumericalCurveClasses Y.hom)
      (energyOnEffectiveNumericalClasses Y.hom A)) :=
  HodgeAtoms.ESeries.finiteDegreeSubalgebra (R := R)
    (novikov_ring.actualNovikovGrading Y N)
    (energyOnEffectiveNumericalClasses Y.hom A)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
