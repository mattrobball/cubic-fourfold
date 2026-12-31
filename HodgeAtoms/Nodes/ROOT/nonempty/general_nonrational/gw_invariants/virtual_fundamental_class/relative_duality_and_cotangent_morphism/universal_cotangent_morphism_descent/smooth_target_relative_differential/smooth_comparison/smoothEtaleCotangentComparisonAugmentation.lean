module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_standard_smooth_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal


@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

variable {Y B : Scheme.{u}} (p : Y ⟶ B) [hpSmooth : Smooth p]
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

include hpSmooth in
/-- Smoothness identifies the small étale cotangent complex with its relative
differential sheaf in degree zero. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso"]
theorem smoothEtaleCotangentComparisonAugmentation :
    IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Sheaf.RingedToposMorphism.structureMap φ)).choose) := by
  apply smoothEtaleCotangentComparisonAugmentation_ofLocalIso p hY hB
  intro y
  obtain ⟨U, hU, V, hV, hy, e, hStandard⟩ := Smooth.exists_isStandardSmooth p y
  refine ⟨U, hU, V, hV, hy, e, schemeStack_isDeligneMumford V.toScheme,
    schemeStack_isDeligneMumford U.toScheme, ?_⟩
  intro instV
  letI := instV
  exact smoothEtaleCotangentComparisonAugmentation_standardSmoothAffine
    p U V e (schemeStack_isDeligneMumford V.toScheme)
    (schemeStack_isDeligneMumford U.toScheme) hU hV hStandard

end HodgeAtoms.Stack
