module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A bundle on the quotient is a descended moving coefficient precisely when its dual carries
the labelled linearization of the given term of the moving complex. -/
theorem isDescendedMovingCoefficient_iff_labelled {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D) (j : ℤ)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) D.fixed.stack D.fixed.action).X) :
    IsDescendedMovingCoefficient R j N ↔
      let F := D.inclusion.stack
      let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
      let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))
      let t := (stackActionQuotientAtlasMap G F (trivialCoherentAction _ F.val)).left
      let B : StackFiniteLocallyFreeModule
        (stackActionQuotient G F (trivialCoherentAction _ F.val)).X := stackFiniteLocallyFree_dual N
      ∃ ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅
            R.moving.bundles.complex.X j,
        IsLabelledQuotientModuleLinearization G F T (splitTorusOverSpecIso k (ULift.{u} (Fin 1)))
          D.inclusion.isDM.1 (groupSchemeActionProduct_isDeligneMumford T D.fixed.toStackOver
            D.inclusion.isDM.1) B _ ε (R.moving.bundles.lin j).lin := by
  rfl

end HodgeAtoms
