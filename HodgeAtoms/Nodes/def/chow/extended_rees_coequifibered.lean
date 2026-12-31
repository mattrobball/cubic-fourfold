module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_presheaf
import HodgeAtoms.Nodes.«def».chow.extended_rees_localization

/-!
# The extended Rees algebra of an ideal sheaf is quasi-coherent

The structure map `𝒪_X → 𝒪_X[t, I t⁻¹]` on affine opens is coequifibered: on a basic open
`D(g) ⊆ W` the algebra is the localization of the algebra on `W` away from `g`. So Mathlib's
relative gluing applies and glues the deformation space (Fulton, Intersection Theory, 5.1).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/DeformationSpace.lean
(`isQuasicoherent_extReesAlgebraSheaf`), Apache-2.0. Modified: stated as Mathlib's
`Coequifibered` on the small affine Zariski site.
-/

@[expose] public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite

variable {X : Scheme.{u}}

/-- The structure map `𝒪_X(W) → 𝒪_X(W)[t, I(W) t⁻¹]` of the extended Rees presheaf of a
quasi-coherent ideal sheaf is coequifibered: on a basic open `D(g) ⊆ W` of an affine open `W`
the extended Rees algebra is the localization away from `g` of the one on `W`. -/
@[blueprint "def.chow.extended_rees_coequifibered"]
theorem Scheme.IdealSheafData.extReesStructureMap_coequifibered (I : X.IdealSheafData) :
    (Scheme.IdealSheafData.extReesStructureMap I).Coequifibered := by
  rw [Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway]
  intro U g
  have := U.2.isLocalization_basicOpen g
  exact extendedReesAlgebra.isLocalization_away g _ _ (I.map_ideal_basicOpen ⟨U.1, U.2⟩ g)

end HodgeAtoms
