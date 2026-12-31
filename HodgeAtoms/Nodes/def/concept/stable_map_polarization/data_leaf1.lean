module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.data_leaf1

/-!
# The degree-one Serre twist on standard projective space

For each `N`, use the standard homogeneous grading on the polynomial ring in `N + 1`
variables. The object returned below is the native projective scheme `Proj` over `Spec ℂ`,
paired with its native invertible-sheaf object. Its underlying module sheaf is exactly the
existing homogeneous-local-fraction sheaf in degree one.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical degree-one Serre twisting invertible sheaf on standard projective space over
`Spec ℂ`, with underlying module exactly `Proj.twistingSheaf _ 1`.

The coefficient ring is `ℂ` because this node is `O(1)` on `P^N_ℂ` (the general
relative `Proj` over a coefficient ring is packaged by `relativeProjOverComplex`, which
is `Proj.toSpecCoeff` in `Over`; here it is specialised to the standard graded complex
polynomial ring). -/
@[blueprint "def.concept.stable_map_polarization.data_leaf1"]
def standardProjectiveO1 (N : ℕ) :
    Σ P : Over (Spec (CommRingCat.of ℂ)),
      TauCeti.AlgebraicGeometry.InvertibleSheaf P.left := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let P : Over (Spec (CommRingCat.of ℂ)) :=
    relativeProjOverComplex (MvPolynomial (Fin (N + 1)) ℂ) 𝒜
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left :=
    ⟨Proj.twistingSheaf 𝒜 1, private_decl% (standardProjectiveO1_isInvertible N)⟩
  exact ⟨P, L⟩

end

end
