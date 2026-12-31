module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.Topology.List
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.UniformSpace.Ultra.Constructions
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/- The coefficient used by both the restricted correlator series and the
   fixed-class polynomiality statement. -/
@[blueprint "HodgeAtoms.restrictedProductCoefficient"]
noncomputable def restrictedProductCoefficient
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Fin (s + 1) →
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (α β γ :
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) : ℂ := by
  classical
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HC : ℕ → Type := fun r =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let I := Option {i : Fin (s + 1) // m < i.val}
  let vars : List {i : Fin (s + 1) // m < i.val} :=
    (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
  let unit : ⨁ r : ℕ, HC r :=
    DirectSum.of HC 0 (T.singularCohomologyZeroOne (k := ℂ))
  let blocks (ex : I →₀ ℕ) : List (⨁ r : ℕ, HC r) :=
    List.replicate (ex none) unit ++
      vars.flatMap (fun i => List.replicate (ex (some i)) (φ i.val))
  exact numericalPrimaryCorrelator Y (3 + (blocks ex).length) δ
    (Fin.append ![α, β, γ] (blocks ex).get) /
      ((ex.prod fun _ n => n.factorial : ℕ) : ℂ)

/-- The class in total complex singular cohomology of the `j`-th member of a complex basis of
the complexified rational Hodge class space `A_Y`. -/
noncomputable def restrictedBulkInsertion
    (Y : SmoothProjectiveComplexVariety) (s : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1) (j : Fin (s + 1)) :
    ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n :=
  complexPointULiftToBetti Y.over (φ j).val

/-- The restricted correlator `c_x(α, β, γ)`: its coefficient at `Q^d x^n` is the numerical
genus-zero primary correlator of `α, β, γ`, then `n₀` copies of the unit and, for each `i > m`
in increasing order, `nᵢ` copies of `φᵢ`, divided by `n₀! Π_{i>m} nᵢ!`. -/
noncomputable def restrictedCorrelatorSeries
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (α β γ : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A) :=
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let I : Type := Option {i : Fin (s + 1) // m < i.val}
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let toHC := complexBettiToTauCeti T
  let φC : Fin (s + 1) → X := restrictedBulkInsertion Y s φ
  let Ndim := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension Ndim Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  letI : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hP := private_decl% (smoothProjectiveComplexVariety_isGrothendieckProjective Y)
  { coeff := fun d =>
      (fun ex : I →₀ ℕ =>
        restrictedProductCoefficient Y s m (fun j => toHC (φC j)) d
          (toHC α) (toHC β) (toHC γ) ex : MvPowerSeries I ℂ)
    finite_lt := fun E =>
      (boundedDegreeFiniteness Y hP Ndim A hA E).1.subset (fun _ hd => hd.2.le) }


end HodgeAtoms
