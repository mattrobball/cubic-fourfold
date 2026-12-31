module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.lin_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Ordinary labelled descent of the given term suffices, by biduality. -/
theorem exists_descendedMovingCoefficient_iff {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D) (j : ℤ) :
    (∃ N, IsDescendedMovingCoefficient R j N) ↔
    let F := D.inclusion.stack
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))
    let t := (stackActionQuotientAtlasMap G F (trivialCoherentAction _ F.val)).left
    ∃ (B : StackFiniteLocallyFreeModule (stackActionQuotient G F
        (trivialCoherentAction _ F.val)).X)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅
          R.moving.bundles.complex.X j),
      IsLabelledQuotientModuleLinearization G F T (splitTorusOverSpecIso k (ULift.{u} (Fin 1)))
        D.inclusion.isDM.1 (groupSchemeActionProduct_isDeligneMumford T D.fixed.toStackOver
          D.inclusion.isDM.1) B _ ε (R.moving.bundles.lin j).lin := by
  constructor
  · rintro ⟨N, ε, hε⟩
    exact ⟨stackFiniteLocallyFree_dual N, ε, hε⟩
  · rintro ⟨B, ε, hε⟩
    have h := isLabelledQuotientModuleLinearization_dual_dual _ _ _ _ _ _ B _ ε _ hε
    exact ⟨stackFiniteLocallyFree_dual B, _, h⟩

end HodgeAtoms
