module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.existsClosedProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.pullback_transport_apply
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false


local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
set_option cleanup.letToHave false
open scoped AlgebraicGeometry

/-- The lift of sections of the pullback of the ideal sheaf to sections of the
conormal sheaf, as a morphism of ulifted module presheaves. -/
noncomputable def conormalLift {U P : Scheme.{0}} {i : U ⟶ P} [IsClosedImmersion i] :
    uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val :=
  PresheafOfModules.homMk
    (Functor.whiskerRight
      ((PresheafOfModules.toPresheaf _).map i.conormalObjIsoPullbackKer.inv.val)
      AddCommGrpCat.uliftFunctor.{1, 0})
    (fun A r m => congrArg ULift.up
      ((i.conormalObjIsoPullbackKer.inv.val.app A).hom.map_smul r m.down))

/-- The lift of a section of the pulled-back ideal sheaf is the ulift of its
image under the inverse conormal comparison. -/
theorem conormalLift_app {U P : Scheme.{0}} {i : U ⟶ P} [IsClosedImmersion i]
    (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)) :
    conormalLift.app (op W) (ULift.up s) =
      ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s) := by
  rfl

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- Transport of the chart mate section formula from models of the actual
conormal sheaves to models of the pulled-back ideal sheaves along the conormal
lift. -/
theorem conormalLift_chartMate
    {U P U' P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (w : i' ≫ r = h ≫ i)
    {M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    (b : uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (b' : uliftModulePresheaf.{1} U'.ringCatSheaf.obj i'.conormal.obj.val ≅
      schemeEtaleZariskiModulePresheaf U' M')
    (hm : HEq model.hom (conormalLift ≫ b.hom))
    (hm' : HEq model'.hom (conormalLift ≫ b'.hom))
    (m : M ⟶ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM U'))).obj M')
    (hb : ∀ (W : U.Opens) (s : Γ(i.conormal.obj, W)),
      b'.hom.app (op (h ⁻¹ᵁ W))
          (ULift.up ((conormalSquareMap w).app (h ⁻¹ᵁ W)
            (h.pullbackSections i.conormal.obj W s))) =
        chartMateSection h m W (b.hom.app (op W) (ULift.up s))) :
    ∀ (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up
          (((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
            conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom).app (h ⁻¹ᵁ W)
            (h.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf) W s))) =
        chartMateSection h m W (model.hom.app (op W) (ULift.up s)) := by
  intro W s
  have hm_eq : model.hom = conormalLift ≫ b.hom := eq_of_heq hm
  have hm'_eq : model'.hom = conormalLift ≫ b'.hom := eq_of_heq hm'
  have ht : model.hom.app (op W) (ULift.up s) =
      b.hom.app (op W) (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s)) := by
    rw [hm_eq]
    show b.hom.app (op W) (conormalLift.app (op W) (ULift.up s)) = _
    rw [conormalLift_app]
  have hf : ((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
        conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom).app (h ⁻¹ᵁ W)
        (h.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf) W s) =
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom (h ⁻¹ᵁ W)
        ((conormalSquareMap w).app (h ⁻¹ᵁ W)
          (h.pullbackSections i.conormal.obj W
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s))) := by
    exact congrArg (fun y => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom
        (h ⁻¹ᵁ W) ((conormalSquareMap w).app (h ⁻¹ᵁ W) y))
      (HodgeAtoms.pullbackSections_map_apply h i.conormalObjIsoPullbackKer.inv W s)
  have ht' : model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up
        (((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
          conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom).app (h ⁻¹ᵁ W)
          (h.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf) W s))) =
      b'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up
        ((conormalSquareMap w).app (h ⁻¹ᵁ W)
          (h.pullbackSections i.conormal.obj W
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s)))) := by
    rw [hm'_eq, hf]
    have hcomp : (conormalLift ≫ b'.hom).app (op (h ⁻¹ᵁ W)) (ULift.up
          (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom (h ⁻¹ᵁ W)
            ((conormalSquareMap w).app (h ⁻¹ᵁ W)
              (h.pullbackSections i.conormal.obj W
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s))))) =
        b'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up
          ((conormalSquareMap w).app (h ⁻¹ᵁ W)
            (h.pullbackSections i.conormal.obj W
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s)))) := by
      show b'.hom.app (op (h ⁻¹ᵁ W)) (conormalLift.app (op (h ⁻¹ᵁ W)) _) = _
      rw [conormalLift_app]
      congr 1
      congr 1
      have hinv := congrArg (fun φ => Scheme.Modules.Hom.app φ (h ⁻¹ᵁ W)
        ((conormalSquareMap w).app (h ⁻¹ᵁ W)
          (h.pullbackSections i.conormal.obj W
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s))))
        i'.conormalObjIsoPullbackKer.hom_inv_id
      exact hinv
    exact hcomp
  rw [ht', ht]
  exact hb W (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s)

end HodgeAtoms.Stack.CotangentLocal
