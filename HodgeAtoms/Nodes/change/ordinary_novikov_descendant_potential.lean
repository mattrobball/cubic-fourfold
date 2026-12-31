module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_descendant_novikov_degree_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Each bulk monomial of the ordinary descendant potential, for rational
cohomology insertions with a nonnegative cotangent-line power and a parity
at each label (the parity agreeing with the degree of every nonzero
component of the insertion), as an element of the actual complex graded
Novikov ring. -/
@[blueprint "ordinary_novikov_descendant_potential"]
def ordinaryNovikovDescendantPotential (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {J : Type*} [LinearOrder J] (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (power : J → ℕ) (odd : J → Bool)
    (compat : ∀ j r, insertion j r ≠ 0 → odd j = decide (r % 2 = 1)) (m : J →₀ ℕ) :
    novikovRing ℂ Y.over N A hA := by
  let value (d : effectiveNumericalCurveClasses Y.structureMap) : ℂ :=
    (ordinaryRationalDescendantPotentialCoefficient Y insertion power odd compat d m : ℚ)
  let series : TauCeti.NovikovSeries ℂ _ (energyOnEffectiveNumericalClasses Y.structureMap A) :=
    { coeff := value
      finite_lt := fun b => ((ampleEnergy_nonneg_and_finite Y.structureMap A hA).2 b).subset
        (fun _ h => h.2) }
  refine ⟨series, ?_⟩
  change (novikov_ring.actualNovikovGrading Y.over N '' series.support).Finite
  refine (ordinaryDescendantNovikovDegreeSupport Y N insertion power odd compat m).subset (Set.image_mono ?_)
  intro d hd hz
  apply TauCeti.NovikovSeries.mem_support.mp hd
  change (ordinaryRationalDescendantPotentialCoefficient Y insertion power odd compat d m : ℂ) = 0
  exact_mod_cast hz

end HodgeAtoms
