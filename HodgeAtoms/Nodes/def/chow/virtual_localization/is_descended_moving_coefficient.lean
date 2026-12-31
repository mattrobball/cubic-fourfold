module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.fixed

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

universe u
variable {k : Type u} [Field k] {D : TorusObstructionFixedData k}
  (R : MovingBundleResolution D) (j : ℤ)
  (N : StackFiniteLocallyFreeModule (stackActionQuotient
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) D.fixed.stack D.fixed.action).X)

/-- The dual coefficient on the quotient induces the given labelled linearization of the moving complex in degree j. -/
@[blueprint "is_descended_moving_coefficient"]
def IsDescendedMovingCoefficient : Prop :=
  let F := D.inclusion.stack
  let hF := D.inclusion.isDM.1
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
  let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))
  let atlas : StackInGroupoids.Hom (StackOver.ofSlice F.val F.property.1 F.property.2).X
      (stackActionQuotient G F (trivialCoherentAction _ F.val)).X := (stackActionQuotientAtlasMap G F (trivialCoherentAction _ F.val)).left
  let B := stackFiniteLocallyFree_dual N
  let M := R.moving.bundles.complex.X j
  ∃ e : (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F.val F.property.1 F.property.2).X).hom).obj
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (Z := (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (Y := (stackActionQuotient G F (trivialCoherentAction _ F.val)).X) atlas B)) ≅ M,
    IsLabelledQuotientModuleLinearization G F T (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) hF
      (groupSchemeActionProduct_isDeligneMumford T D.fixed.toStackOver hF)
      B M e (R.moving.bundles.lin j).lin

end HodgeAtoms
