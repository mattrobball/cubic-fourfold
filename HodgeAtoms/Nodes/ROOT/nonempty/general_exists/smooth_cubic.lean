module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An equation of a smooth cubic fourfold: a nonzero homogeneous polynomial of degree three in six
complex variables whose hypersurface is smooth. -/
@[blueprint "nl_smooth_cubic_equation"]
structure SmoothCubicEquation where
  /-- The polynomial. -/
  form : MvPolynomial (Fin 6) ℂ
  /-- The polynomial is not zero. -/
  ne_zero : form ≠ 0
  /-- The polynomial is homogeneous of degree three. -/
  mem_homogeneous : form ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3
  /-- The hypersurface is smooth. -/
  smooth : («def.parameter_space_of_cubics.cubic_hypersurface» form ne_zero mem_homogeneous).2

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The hypersurface of a smooth cubic equation. -/
noncomputable abbrev hypersurface : Over (Spec (CommRingCat.of ℂ)) :=
  («def.parameter_space_of_cubics.cubic_hypersurface» F.form F.ne_zero F.mem_homogeneous).1

/-- The complex points of the hypersurface of a smooth cubic equation. -/
noncomputable abbrev Points : Type := ComplexPoint F.hypersurface

instance : Smooth F.hypersurface.hom := F.smooth

instance : SmoothOfRelativeDimension 4 F.hypersurface.hom :=
  cubicHypersurface_smoothOfRelativeDimension_four F.form F.ne_zero F.mem_homogeneous F.smooth

instance : IsProjective F.hypersurface.hom :=
  cubicHypersurface_isProjective F.form F.ne_zero F.mem_homogeneous F.smooth

instance : IsIntegral F.hypersurface.left :=
  (cubicHypersurface_isIntegral F.form F.ne_zero F.mem_homogeneous F.smooth).1

instance : CompactSpace F.Points :=
  (analytic_manifold_orientation_fundamental_class 4 F.hypersurface).1.1

instance : ConnectedSpace F.Points :=
  (analytic_manifold_orientation_fundamental_class 4 F.hypersurface).1.2.1

instance : T2Space F.Points :=
  (analytic_manifold_orientation_fundamental_class 4 F.hypersurface).1.2.2.1

instance : SecondCountableTopology F.Points :=
  (analytic_manifold_orientation_fundamental_class 4 F.hypersurface).1.2.2.2.1

instance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω F.Points :=
  (analytic_manifold_orientation_fundamental_class 4 F.hypersurface).1.2.2.2.2

instance : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ F.Points :=
  (underlyingRealTangent 4 (by simp) F.Points).2.1


end SmoothCubicEquation

end HodgeAtoms
