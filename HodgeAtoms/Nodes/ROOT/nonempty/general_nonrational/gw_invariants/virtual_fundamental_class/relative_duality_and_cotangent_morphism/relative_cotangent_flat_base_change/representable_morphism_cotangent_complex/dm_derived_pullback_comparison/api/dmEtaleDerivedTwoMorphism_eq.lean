module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y : StackInGroupoids.{u}}

local instance (φ : RingedToposMorphism (EtaleRing X) (EtaleRing Y)) :
    (modulePullback (EtaleRing X) (EtaleRing Y) φ).Additive :=
  flatKFlatCochainPullbackMuCommAdditiveAux (EtaleRing X) (EtaleRing Y) φ

variable
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]

local instance (φ : RingedToposMorphism (EtaleRing X) (EtaleRing Y)) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback (EtaleRing X) (EtaleRing Y) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (EtaleRing X) (EtaleRing Y) φ).choose_spec.2

/-- `dmEtaleDerivedTwoMorphism` is the total derived two-morphism comparison selected for the
induced étale ringed-topos two-cell isomorphism of the invertible 2-cell. -/
theorem dmEtaleDerivedTwoMorphism_eq
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : StackInGroupoids.Hom Y X}
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor)) f g) :
    dmEtaleDerivedTwoMorphism hX hY a =
      totalPullbackTwoMorphismComparison.{u + 1} (etaleRingedToposTwoCellIso hX hY a) := by
  rfl

end HodgeAtoms.Stack
