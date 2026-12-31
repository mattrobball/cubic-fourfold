module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Subalgebra.Order
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sigma.Interval
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Topology.Algebra.Order.Module
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.List
public import Mathlib.Topology.Order.Separable
public import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- Package the coefficients of a numerical genus-zero three-point series
in its homogeneous piece of the signed bulk ring. -/
@[blueprint "bulk_correlator_series"]
noncomputable def bulkCorrelatorSeries
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i j k : Fin (L + 1)) :
    (bulkSeriesRing Y A hA L φ deg hφ hunit).1 := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  letI : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  let hP := private_decl% (smoothProjectiveComplexVariety_isGrothendieckProjective Y)
  let R := novikovRing ℂ Y.over N A hA
  let M := effectiveNumericalCurveClasses Y.structureMap
  let g := actualNovikovGrading Y.over N
  let e := energyOnEffectiveNumericalClasses Y.structureMap A
  let w := (deg i : ℤ) + deg j + deg k - 2 * (N : ℤ)
  let d : Fin (L + 1) → ℤ := fun t => 2 - (deg t : ℤ)
  let ε : Fin (L + 1) → ZMod 2 := fun t => (deg t : ZMod 2)
  let pieces : ℤ → Submodule ℂ R := fun v =>
    (TauCeti.NovikovSeries.gradeBy ℂ e g v).comap R.val.toLinearMap
  have h : ∃ _ : GradedAlgebra pieces,
      (∀ v : ℤ, Odd v → pieces v = ⊥) ∧
        (∀ t, (d t : ZMod 2) = ε t) := by
    obtain ⟨grading, hEven, hParity, _⟩ :=
      finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  letI : GradedAlgebra pieces := h.choose
  let F := @HodgeAtoms.signedCoefficientFamily ℂ R inferInstance inferInstance inferInstance pieces inferInstance
    (Fin (L + 1)) inferInstance inferInstance d ε h.choose_spec.1 h.choose_spec.2
  let Index := F.2.2.1
  let family := F.2.2.2.1
  letI : ∀ v, AddCommGroup (family v) := by
    intro v
    change AddCommGroup (∀ I : Index, ↥(pieces (v - Finsupp.weight d I.1)))
    exact @Pi.addCommGroup Index
      (fun I => ↥(pieces (v - Finsupp.weight d I.1)))
      (fun (I : Index) =>
        @Submodule.addCommGroup ℂ R inferInstance inferInstance inferInstance
          (pieces (v - Finsupp.weight d I.1)))
  let series (I : Index) : TauCeti.NovikovSeries ℂ M e :=
    { coeff := fun β => bulkCorrelatorCoefficient Y φ deg hφ i j k β I.1
      finite_lt := fun E =>
        (boundedDegreeFiniteness Y hP N A hA E).1.subset fun _ hβ => hβ.2.le }
  have hgrade (I : Index) :
      series I ∈ TauCeti.NovikovSeries.gradeBy ℂ e g (w - Finsupp.weight d I.1) := by
    refine TauCeti.NovikovSeries.mem_gradeBy_iff.2 ?_
    intro β hβ
    have h := bulkCorrelatorCoefficient_degree Y φ deg hφ i j k β I.1
      (TauCeti.NovikovSeries.mem_support.mp hβ)
    change g β + Finsupp.weight d I.1 = w at h
    change g β = w - Finsupp.weight d I.1
    omega
  let raw (I : Index) : R := ⟨series I, by
    change (g '' (series I).support).Finite
    refine (Set.finite_singleton (w - Finsupp.weight d I.1)).subset ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact TauCeti.NovikovSeries.mem_gradeBy_iff.mp (hgrade I) hβ⟩
  change DirectSum ℤ family
  exact DirectSum.of family w fun I => ⟨raw I, hgrade I⟩

end HodgeAtoms
