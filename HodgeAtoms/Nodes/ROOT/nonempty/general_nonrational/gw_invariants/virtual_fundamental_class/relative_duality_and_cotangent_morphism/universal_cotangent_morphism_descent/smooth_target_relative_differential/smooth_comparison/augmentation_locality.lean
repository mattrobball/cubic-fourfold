module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

/-- The small étale cotangent augmentation is local on the source scheme. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality"]
theorem smoothEtaleCotangentComparisonAugmentation_ofLocalIso
    (hLocal : ∀ y : Y,
      ∃ (U : B.Opens) (hU : IsAffineOpen U)
        (V : Y.Opens) (hV : IsAffineOpen V)
        (hy : y ∈ V) (e : V ≤ p ⁻¹ᵁ U)
        (hVdm : IsDeligneMumford (schemeStack V.toScheme))
        (hUdm : IsDeligneMumford (schemeStack U.toScheme)),
        ∀ [HasDerivedCategory.{u + 1}
          (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))],
          let φLocal := inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme))) hUdm hVdm
          IsIso (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique
              (Sheaf.RingedToposMorphism.structureMap φLocal)).choose)) :
    IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Sheaf.RingedToposMorphism.structureMap φ)).choose) := by
  classical
  choose U hU V hV hy e hVdm hUdm hAug using hLocal
  have hcover : ∀ y : Y, ∃ i : Y, y ∈ V i := fun y => ⟨y, hy y⟩
  apply dmEtaleDerivedIsIso_ofOpenCover hY V hcover hVdm
    (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (Sheaf.RingedToposMorphism.structureMap φ)).choose)
  intro y instV
  exact (smoothEtaleCotangentAugmentation_openRestriction_isIso p hY hB
    (U y) (V y) (e y) (hVdm y) (hUdm y)).2 (hAug y)

end HodgeAtoms.Stack
