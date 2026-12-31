module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {D : TorusObstructionFixedData k}


/-- The moving virtual pullback `i^!_{N_0} : A_*^{T'}(X)_ℚ ⟶ A_*^{T'}(F)_ℚ`, for an equivariant
perfect obstruction theory `φ : E ⟶ τ^{≥-1} L_{X/k}` of a rank-one split torus action, a stabilizing
isogeny `T' ⟶ T`, the inclusion `i : F ⟶ X` of the reparametrized fixed stack and an equivariant
resolution of the moving part of `Li^*E`, whose degree-zero bundle is regarded as a module `N_0` on
`[F/T']`. On the part `F_s` where `N_0` has rank `s` it is, at every good pair in the stable range,
evaluation, specialization to the normal cone of the mixed map of `F_s ⟶ X`, pushforward along
the embedding of the normal cone in the mixed bundle of `N_0` induced by `N_0^∨ ⟶ I/I²`, the inverse
of flat pullback along the bundle, and inverse evaluation. -/
@[blueprint "moving_virtual_pullback"]
def movingVirtualPullback (R : MovingBundleResolution D) :
    (equivariantChowTotalModule D.ambient : Type _) →ₗ[ℚ]
      (equivariantChowTotalModule D.fixed : Type _) :=
  conormalSurjectionTotalPullback (F := D.fixed) (X := D.ambient) D.equivariantInclusion
    D.inclusion.closed (descendedMovingBundleChoice R).conormal

/-- The moving virtual pullback on character-localized equivariant Chow homology. -/
def localizedMovingVirtualPullback (R : MovingBundleResolution D) :
    LocalizedEquivariantChow D.ambient →ₗ[Localization (equivariantChowDenominators.{u} 1)]
      LocalizedEquivariantChow D.fixed :=
  localizedConormalSurjectionPullback (F := D.fixed) (X := D.ambient) D.equivariantInclusion
    D.inclusion.closed (descendedMovingBundleChoice R).conormal

end HodgeAtoms
