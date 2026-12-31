module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.pairing
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.frame
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.atlas
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.assembly1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The conormal sheaf of the subscheme inclusion is finite locally free, of rank `r`. -/
theorem conormal_isFiniteLocallyFree
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    Scheme.Modules.isFiniteLocallyFree I.subscheme (Scheme.Hom.conormal I.subschemeι).obj := by
  have hmr : TopologicalSpace.dim I.subscheme + r = TopologicalSpace.dim X.left := by
    have hJac : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨w, hw⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]
      exact Set.univ_nonempty
    have hwX : IsClosed ({I.subschemeι w} : Set X.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hw
    obtain ⟨k, hkZ, hkX⟩ := hcodim w
    have hZ : Order.coheight w = TopologicalSpace.dim I.subscheme :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) w hw
    have hX : Order.coheight (I.subschemeι w) = TopologicalSpace.dim X.left :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (I.subschemeι w) hwX
    have hkZ' : k = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hkZ.trans hZ)
    have hkX' : k + r = TopologicalSpace.dim X.left := Nat.cast_injective (hkX.trans hX)
    omega
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.hom
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (I.subschemeι ≫ X.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.left - r) (I.subschemeι ≫ X.hom) := by
    rw [show TopologicalSpace.dim X.left - r = TopologicalSpace.dim I.subscheme from by omega]
    exact SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  obtain ⟨hXpure, hZpure, -⟩ :=
    smooth_center_pure_dimensions_and_codimension X.hom (TopologicalSpace.dim X.left) r I (by omega)
  rw [show TopologicalSpace.dim X.left - r + r =
      TopologicalSpace.dim I.subscheme + r from by omega] at hXpure
  rw [show TopologicalSpace.dim X.left - r = TopologicalSpace.dim I.subscheme from by omega] at hZpure
  obtain ⟨-, -, hC, -, -, -⟩ := conormal_sequence I.subscheme X.left X.hom (I.subschemeι ≫ X.hom)
    I.subschemeι rfl (TopologicalSpace.dim I.subscheme) r hXpure hZpure
  exact hC

end HodgeAtoms
