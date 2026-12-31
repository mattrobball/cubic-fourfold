module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import Other.AlgebraicGeometry.ComplexPoint.ManifoldOrientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Complex.Orientation
public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- The integral over `X(ℂ)`, with the complex orientation, of the real part `Re(α ∧ ψ)`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value31"]
noncomputable def primitiveFormIntegral31
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    [AlgebraicGeometry.Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.IsIntegral («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left]
    (α : letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := TauCeti.ComplexManifold.isManifold_real; (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1 (3 + 1))
    (ψ : letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := TauCeti.ComplexManifold.isManifold_real; (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1 (3 + 1)) : ℝ :=
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  let hfin : 2 * Module.finrank ℂ (Fin 4 → ℂ) = (3 + 1) + (3 + 1) := by simp
  let o := (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).reindex (finCongr hfin)
  TauCeti.integralTopForm o
    (fun y => Complex.reCLM.compContinuousAlternatingMap
      (((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ)) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y))
