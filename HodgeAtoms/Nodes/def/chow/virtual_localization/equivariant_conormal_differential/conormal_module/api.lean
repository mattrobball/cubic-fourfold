module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Oka.Geometry.RingedSpace.LocallyRingedSpace.CoherentModuleSections
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInSourceRing

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel inclusion comes from a module map and identifies its sections
with the elements killed by the structure map. -/
theorem dmConormalKernelInclusion_spec :
    let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
    ∃ j : cotangentKernelInSourceRing.{u + 1} φ ⟶ SheafOfModules.unit (ringCatSheaf
        (dmConormalAmbientRing i hX hF)),
      (∀ V x, j.val.app (op V) x = dmConormalKernelInclusion i hX hF V x) ∧
      ∀ U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ, Function.Injective (j.val.app U) ∧
        (∀ x, φ.hom.app U (j.val.app U x) = 0) ∧
        ∀ y : (dmConormalAmbientRing i hX hF).obj.obj U, φ.hom.app U y = 0 → ∃ x, j.val.app U x = y := by
  intro φ
  let J := etaleTopology F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  let q := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ
  refine ⟨kernel.ι q, fun _ _ => rfl, fun U => ⟨?_, ?_, ?_⟩⟩
  · exact SheafOfModules.kernel_ι_val_app_injective q U
  · exact SheafOfModules.val_app_apply_eq_zero_of_mem_kernel q U
  · exact SheafOfModules.exists_kernel_ι_val_app_eq q U

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to conormal classes implements the extension of scalars adjunction. -/
theorem dmConormalClass_homEquiv
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))) :
    let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
    let ψ := (sheafCompose (etaleTopology F.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φ
    ∃ e : (dmConormalModule i hX hF ⟶ M) ≃
        (cotangentKernelInSourceRing.{u + 1} φ ⟶ (SheafOfModules.restrictScalars.{u + 1} ψ).obj M),
      ∀ (t : dmConormalModule i hX hF ⟶ M) (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (x : (cotangentKernelInSourceRing.{u + 1} φ).val.obj (op V)),
        (e t).val.app (op V) x = t.val.app (op V) (dmConormalClass i hX hF V x) := by
  intro φ ψ
  let J := etaleTopology F.toSchPseudofunctor
  let uφ := ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
    (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) uφ
  refine ⟨adj.homEquiv (cotangentKernelInSourceRing.{u + 1} φ) M, ?_⟩
  intro t V x
  rfl

/-- Evaluation on the étale site is geometric evaluation on the underlying sheaf. -/
theorem dmEvaluateDirectImage_eq
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.obj
      (op W)) :
    dmEvaluateDirectImage i hX hF M a y =
      evaluateDirectImageSection (F := (SheafOfModules.toSheaf _ ⋙
        sheafCompose (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)
        (inducedEtaleRingedToposMorphism i hX hF).geometric a y := by
  rfl

end HodgeAtoms

section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack


namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

theorem dmConormalModule_def {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) :
    dmConormalModule i hX hF =
      cotangentKernelInQuotientRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap := by
  rfl

theorem dmConormalKernelInclusion_def {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    dmConormalKernelInclusion i hX hF V x =
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
        ((sheafCompose (etaleTopology F.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism i hX hF).structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
            (etaleTopology F.toSchPseudofunctor)).inv.app
            (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))))).val.app (op V) x := by
  rfl

theorem dmConormalClass_def {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    (eqToHom (dmConormalModule_def i hX hF)).val.app (op V) (dmConormalClass i hX hF V x) =
      ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _)
        ((sheafCompose (etaleTopology F.toSchPseudofunctor) (forget₂ CommRingCat RingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism i hX hF).structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
            (etaleTopology F.toSchPseudofunctor)).inv.app
            (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))).unit.app
        (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap)).val.app (op V) x := by
  rfl

theorem dmConormalPulledBackFunction_def {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W)) :
    dmConormalPulledBackFunction i hX hF a s =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i hX hF).geometric
        (𝟙 (dmConormalAmbientRing i hX hF)) a s := by
  rfl

theorem dmEvaluateDirectImage_def {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.obj
      (op W)) :
    dmEvaluateDirectImage i hX hF M a y =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)
        (inducedEtaleRingedToposMorphism i hX hF).geometric a y := by
  rfl

end HodgeAtoms

end
