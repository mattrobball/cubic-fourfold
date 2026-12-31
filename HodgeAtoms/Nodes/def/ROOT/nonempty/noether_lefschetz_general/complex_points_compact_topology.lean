module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Other.AlgebraicGeometry.ComplexPoint.Basic

public section

open Topology HodgeAtoms
open scoped Manifold ContDiff

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_compact"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_compact»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (hTopology :
      (AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace 5 :
        TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ))) =
          (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance))
    (hProjective : @CompactSpace (Projectivization ℂ (Fin 6 → ℂ))
      (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance)) :
    CompactSpace (cubicFourfoldComplexPoints F hF hhom) := by
  have _hTopology := hTopology
  have _hProjective := hProjective
  have _hAnalytic :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
      F hF hhom hsmooth
  exact isCompact_iff_compactSpace.mp
    (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_hausdorff"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_hausdorff»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (hTopology :
      (AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace 5 :
        TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ))) =
          (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance))
    (hProjective : @T2Space (Projectivization ℂ (Fin 6 → ℂ))
      (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance)) :
    T2Space (cubicFourfoldComplexPoints F hF hhom) := by
  have _hTopology := hTopology
  have _hAnalytic :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
      F hF hhom hsmooth
  letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  letI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) := hProjective
  show T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
  infer_instance

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_second_countable"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_second_countable»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (hTopology :
      (AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace 5 :
        TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ))) =
          (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance))
    (hCompact : CompactSpace (cubicFourfoldComplexPoints F hF hhom)) :
    SecondCountableTopology (cubicFourfoldComplexPoints F hF hhom) ∧
      SecondCountableTopology
      (AlgebraicGeometry.complexAnalytification.obj
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := by
  have _hTopology := hTopology
  have _hCompact := hCompact
  have _hAnalytic :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
      F hF hhom hsmooth
  letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  letI : SecondCountableTopology (Projectivization ℂ (Fin 6 → ℂ)) :=
    Projectivization.instSecondCountableTopology
  letI : SecondCountableTopology ↑(cubicFourfoldComplexPoints F hF hhom) := by
    show SecondCountableTopology ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
    infer_instance
  exact ⟨inferInstance,
    (zeroLocusComplexPointHomeomorph F hF hhom).some.symm.secondCountableTopology
      (Y := ↑(cubicFourfoldComplexPoints F hF hhom))⟩

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.real_dimension_eight_manifold"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.real_dimension_eight_manifold»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    ∃ (charts : ChartedSpace (Fin 8 → ℝ) (cubicFourfoldComplexPoints F hF hhom)),
      letI := charts
      IsManifold 𝓘(ℝ, Fin 8 → ℝ) 0
        (cubicFourfoldComplexPoints F hF hhom) := by
  obtain ⟨_, _, _, _, _, charts, _, _, _, _⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
      F hF hhom hsmooth
  letI := charts
  let e : (Fin 4 → ℂ) ≃ₜ (Fin 8 → ℝ) :=
    (Homeomorph.piCongrRight fun _ =>
      Complex.equivRealProdCLM.toHomeomorph.trans
        (Homeomorph.piFinTwo fun _ : Fin 2 => ℝ).symm).trans
      ((Homeomorph.piCurry).symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ : Fin (4 * 2) => ℝ)
          (finProdFinEquiv (m := 4) (n := 2))))
  letI : ChartedSpace (Fin 8 → ℝ) (Fin 4 → ℂ) := e.symm.chartedSpace
  exact ⟨ChartedSpace.comp (Fin 8 → ℝ) (Fin 4 → ℂ) _, inferInstance⟩

