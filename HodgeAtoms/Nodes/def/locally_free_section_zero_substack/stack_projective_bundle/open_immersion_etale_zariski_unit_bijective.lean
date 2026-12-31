module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.module_pullback_comp_unit_bijective_of_factors
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.module_pullback_direct_image_unit_bijective_of_comp
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_projection
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import StacksFrontier.AlgebraicGeometry.Stacks.AutomorphismGroupGroundFieldExtension
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.LocalComparisonPseudonaturalProofRightAdjoint
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorBilinEquivApply
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

attribute [-instance] CategoryTheory.Regular.toHasFiniteLimits
  CategoryTheory.IsGrothendieckAbelian.hasColimits
  CategoryTheory.instHasColimitsOfSizeOfIsLocallyPresentable
  CategoryTheory.IsCardinalLocallyPresentable.toHasColimitsOfSize

universe u w

/-- Transporting sectionwise bijectivity of an adjunction unit on `SheafOfModules`
across an isomorphism of left adjoints. -/
private theorem unitBijectiveOfAdjIsoModulesAux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    {𝒟 : Type*} [Category.{w} 𝒟]
    {L₁ L₂ : SheafOfModules.{w} R ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ SheafOfModules.{w} R}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ≅ L₁)
    (M : SheafOfModules.{w} R) (X : C)
    (h₁ : Function.Bijective ((adj₁.unit.app M).val.app (op X))) :
    Function.Bijective ((adj₂.unit.app M).val.app (op X)) := by
  have hcomm := Stacks.Mates.unit_comp_conjugateIsoEquiv_inv_app adj₁ adj₂ α M
  have hval := congrArg (fun g => (g.val.app (op X) : _ → _)) hcomm
  have hR₁ : Function.Bijective ((R₁.map (α.inv.app M)).val.app (op X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      ((SheafOfModules.evaluation R (op X)).map_isIso (R₁.map (α.inv.app M)))
  have hconj : Function.Bijective
      (((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj M)).val.app (op X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      ((SheafOfModules.evaluation R (op X)).map_isIso
        ((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj M)))
  have hcomp : Function.Bijective
      (((adj₂.unit.app M).val.app (op X) ≫
        ((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj M)).val.app (op X)) : _ → _) := by
    change Function.Bijective
      (((adj₂.unit.app M ≫ (conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj M)).val.app (op X)) : _ → _)
    rw [hval]
    exact hR₁.comp h₁
  exact (Function.Bijective.of_comp_iff' hconj _).mp hcomp

/-- Transporting sectionwise bijectivity of an adjunction unit on `Sheaf J (Type w)`
across an isomorphism of left adjoints. -/
private theorem unitBijectiveOfAdjIsoTypesAux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {𝒟 : Type*} [Category.{w} 𝒟]
    {L₁ L₂ : Sheaf J (Type w) ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ Sheaf J (Type w)}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ≅ L₁)
    (F : Sheaf J (Type w)) (X : C)
    (h₁ : Function.Bijective ((adj₁.unit.app F).hom.app (op X))) :
    Function.Bijective ((adj₂.unit.app F).hom.app (op X)) := by
  have hcomm := Stacks.Mates.unit_comp_conjugateIsoEquiv_inv_app adj₁ adj₂ α F
  have hval := congrArg (fun g => (g.hom.app (op X) : _ → _)) hcomm
  have hR₁ : Function.Bijective ((R₁.map (α.inv.app F)).hom.app (op X)) := by
    have : IsIso ((R₁.map (α.inv.app F)).hom.app (op X)) :=
      ((sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj (op X)).map_isIso
        (R₁.map (α.inv.app F)))
    exact (isIso_iff_bijective _).mp this
  have hconj : Function.Bijective
      (((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj F)).hom.app (op X)) := by
    have : IsIso (((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj F)).hom.app (op X)) :=
      ((sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj (op X)).map_isIso
        ((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj F)))
    exact (isIso_iff_bijective _).mp this
  have hcomp : Function.Bijective
      (((conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj F)).hom.app (op X) ∘
        (adj₂.unit.app F).hom.app (op X)) := by
    change Function.Bijective
      ((adj₂.unit.app F ≫ (conjugateIsoEquiv adj₁ adj₂ α).inv.app (L₂.obj F)).hom.app (op X))
    rw [hval]
    exact hR₁.comp h₁
  exact (Function.Bijective.of_comp_iff' hconj _).mp hcomp

set_option backward.isDefEq.respectTransparency false in
/-- If a ringed-topos morphism `φ` has an isomorphic structure map and its
geometric adjunction unit is bijective on sections over `X` for the underlying
sheaf of types of `M`, then its module pullback–direct image adjunction unit
at `M` is bijective on sections over `X`. -/
private theorem modulePullbackUnitBijectiveOfIsoRingMapAndGeoAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (hStruct : IsIso φ.structureMap)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (X : C)
    (hgeo : Function.Bijective
      ((φ.geometric.adj.unit.app
        ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj M)).hom.app (op X))) :
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M).val.app (op X)) := by
  have : IsIso φ.structureMap := hStruct
  let ψ := Sheaf.modulePullbackRingMap φ
  let ψ_plain : ringCatSheaf ((ringedInverseImage φ.geometric).obj R) ⟶ ringCatSheaf S :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap
  have : IsIso ψ_plain := Functor.map_isIso _ φ.structureMap
  let eψ : ringCatSheaf ((ringedInverseImage φ.geometric).obj R) ≅ ringCatSheaf S := asIso ψ_plain
  have hψ_app : ∀ V, ψ.hom.app V = eψ.hom.hom.app V := by
    intro V
    change ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap).hom.app V ≫
      𝟙 ((ringCatSheaf S).obj.obj V) = _
    rw [Category.comp_id]
    rfl
  let N := (Sheaf.moduleInverseImage φ.geometric R).obj M
  let P_push : SheafOfModules.{w} (ringCatSheaf S) ⥤
      SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) :=
    SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ
  let Q_inv : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⥤
      SheafOfModules.{w} (ringCatSheaf S) :=
    SheafOfModules.restrictScalars.{w} eψ.inv
  let ePush : SheafOfModules.{w} (ringCatSheaf S) ≌
      SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) :=
    CategoryTheory.Equivalence.mk P_push Q_inv
      (NatIso.ofComponents
        (fun X₀ =>
          { hom :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{w}).obj (X₀.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : X₀.val.obj V)
                        have hlr : ((ψ.hom.app V).hom ((eψ.inv.hom.app V).hom r) :
                            (ringCatSheaf S).obj.obj V) = r := by
                          rw [hψ_app V]
                          exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) eψ.inv_hom_id) r
                        exact congrArg (fun a : (ringCatSheaf S).obj.obj V => a • m) hlr)
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            inv :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{w}).obj (X₀.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : X₀.val.obj V)
                        have hlr : ((ψ.hom.app V).hom ((eψ.inv.hom.app V).hom r) :
                            (ringCatSheaf S).obj.obj V) = r := by
                          rw [hψ_app V]
                          exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) eψ.inv_hom_id) r
                        exact (congrArg (fun a : (ringCatSheaf S).obj.obj V => a • m) hlr).symm)
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            hom_inv_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl
            inv_hom_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl })
        (fun _ => by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ConcreteCategory.hom_ext; intro m; rfl))
      (NatIso.ofComponents
        (fun Y₀ =>
          { hom :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{w}).obj (Y₀.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : Y₀.val.obj V)
                        have hlr : (eψ.inv.hom.app V).hom ((ψ.hom.app V).hom r) = r := by
                          rw [hψ_app V]
                          exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) eψ.hom_inv_id) r
                        exact (congrArg
                          (fun a : (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)).obj.obj V => a • m)
                          hlr).symm)
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            inv :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{w}).obj (Y₀.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : Y₀.val.obj V)
                        have hlr : (eψ.inv.hom.app V).hom ((ψ.hom.app V).hom r) = r := by
                          rw [hψ_app V]
                          exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) eψ.hom_inv_id) r
                        exact congrArg
                          (fun a : (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)).obj.obj V => a • m)
                          hlr)
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            hom_inv_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl
            inv_hom_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl })
        (fun _ => by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ConcreteCategory.hom_ext; intro m; rfl))
  have : Q_inv.IsEquivalence := ePush.isEquivalence_inverse
  let eInvAdj := ePush.symm.toAdjunction
  let αPull : SheafOfModules.pullback.{w} ψ ≅ Q_inv :=
    Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction.{w} ψ) eInvAdj
  have hScalIso : IsIso ((SheafOfModules.pullbackPushforwardAdjunction.{w} ψ).unit.app N) :=
    Stacks.SheafOfModules.isIso_unit_app_of_isoFullyFaithful
      (SheafOfModules.pullbackPushforwardAdjunction.{w} ψ) αPull.symm inferInstance inferInstance N
  have hScalDirIso : IsIso
      ((Sheaf.moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w} ψ).unit.app N)) :=
    Functor.map_isIso _ _
  have hscal : Function.Bijective
      (((Sheaf.moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w} ψ).unit.app N)).val.app (op X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      ((SheafOfModules.evaluation (ringCatSheaf R) (op X)).map_isIso
        ((Sheaf.moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map
          ((SheafOfModules.pullbackPushforwardAdjunction.{w} ψ).unit.app N)))
  have hgeo' : Function.Bijective
      (((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app (op X)) := hgeo
  exact Sheaf.modulePullbackDirectImageUnitBijectiveOfComp R S φ M
    (Sheaf.modulePullbackCompUnitBijectiveOfFactors R S φ M hgeo' hscal)

/-- If every object `W` of a small site `(D, J)` has at most one morphism to `Z`,
then `Over.forget Z` is fully faithful and the unit of its cocontinuous slice
adjunction at any sheaf of types `F` is bijective on sections over `Z`. -/
private theorem subterminalOverGeometricUnitBijectiveAux
    {D : Type w} [SmallCategory D] (J : GrothendieckTopology D) (Z : D)
    (hSub : ∀ W : D, Subsingleton (W ⟶ Z)) (F : Sheaf J (Type w)) :
    Function.Bijective
      ((((Over.forget Z).sheafAdjunctionCocontinuous (Type w) (J.over Z) J).unit.app F).hom.app
        (op Z)) := by
  have : (Over.forget Z).Full :=
    ⟨fun {A B} f => ⟨Over.homMk f (Subsingleton.elim _ _), rfl⟩⟩
  have : (Over.forget Z).op.Full := inferInstance
  have : (Over.forget Z).op.Faithful := inferInstance
  have hcomp := Functor.ranCounit_app_app_ranAdjunction_unit_app_app
    (L := (Over.forget Z).op) (H := Type w) F.obj (op (Over.mk (𝟙 Z)))
  have hcounitIso : IsIso
      (((Over.forget Z).op.ranCounit.app ((Over.forget Z).op ⋙ F.obj)).app (op (Over.mk (𝟙 Z)))) := by
    rw [← Functor.ranAdjunction_counit]
    have hnat : IsIso (((Over.forget Z).op.ranAdjunction (Type w)).counit.app
        ((Over.forget Z).op ⋙ F.obj)) := inferInstance
    exact NatIso.isIso_app_of_isIso _ _
  have hcompIso : IsIso
      ((((Over.forget Z).op.ranAdjunction (Type w)).unit.app F.obj).app (op Z) ≫
        ((Over.forget Z).op.ranCounit.app ((Over.forget Z).op ⋙ F.obj)).app (op (Over.mk (𝟙 Z)))) := by
    change IsIso ((((Over.forget Z).op.ranAdjunction (Type w)).unit.app F.obj).app
        ((Over.forget Z).op.obj (op (Over.mk (𝟙 Z)))) ≫
      ((Over.forget Z).op.ranCounit.app ((Over.forget Z).op ⋙ F.obj)).app (op (Over.mk (𝟙 Z))))
    rw [hcomp]
    infer_instance
  have hunitIso : IsIso
      ((((Over.forget Z).op.ranAdjunction (Type w)).unit.app F.obj).app (op Z)) :=
    IsIso.of_isIso_comp_right
      ((((Over.forget Z).op.ranAdjunction (Type w)).unit.app F.obj).app (op Z))
      (((Over.forget Z).op.ranCounit.app ((Over.forget Z).op ⋙ F.obj)).app (op (Over.mk (𝟙 Z))))
  have heq := congrArg (fun t => t.app (op Z))
    ((Over.forget Z).sheafAdjunctionCocontinuous_unit_app_hom (Type w) (J.over Z) J F)
  rw [heq]
  exact (isIso_iff_bijective _).mp hunitIso

/-- Part 1 (Zariski): for an open subset `U'` of `P`, the module
pullback–direct image adjunction unit along `zariskiLiftedRingedToposMorphism U'.ι`
is bijective on sections over `U'`. -/
private theorem zariskiOpenImmersionUnitBijectiveAux (P : Scheme.{u}) (U' : P.Opens)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} U'.toScheme).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} U'.ι)).unit.app M).val.app
        (op (AsSmall.equiv.functor.obj U'))) := by
  classical
  let T := U'.toScheme
  let j : T ⟶ P := U'.ι
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} U'.ι
  let eP : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let eT : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let JP0 := Opens.grothendieckTopology P
  let JT0 := Opens.grothendieckTopology T
  let JP := eP.inverse.inducedTopology JP0
  let JT := eT.inverse.inducedTopology JT0
  let F_site : AsSmall.{u + 1} P.Opens ⥤ AsSmall.{u + 1} T.Opens :=
    eP.inverse ⋙ Opens.map j.base ⋙ eT.functor
  let L_site : AsSmall.{u + 1} T.Opens ⥤ AsSmall.{u + 1} P.Opens :=
    eT.inverse ⋙ j.opensFunctor ⋙ eP.functor
  let : (Opens.map j.base ⋙ eT.functor).IsContinuous JP0 JT :=
    Functor.isContinuous_comp _ _ JP0 JT0 JT
  let : F_site.IsContinuous JP JT := Functor.isContinuous_comp _ _ JP JP0 JT
  let : (j.opensFunctor ⋙ eP.functor).IsContinuous JT0 JP :=
    Functor.isContinuous_comp _ _ JT0 JP0 JP
  let : L_site.IsContinuous JT JP := Functor.isContinuous_comp _ _ JT JT0 JP
  let adj_site : L_site ⊣ F_site :=
    ((eT.symm.toAdjunction.comp (j.opensFunctorAdjunction.comp eP.toAdjunction)).ofNatIsoLeft
      (Functor.associator _ _ _).symm).ofNatIsoRight (Functor.associator _ _ _)
  -- Step 1: Geometric adjunction unit at `op (eP.functor.obj U')` is bijective.
  let adj_sh := adj_site.sheafPushforwardContinuous (E := Type (u + 1)) JT JP
  have hCounitIso : IsIso (adj_site.counit.app (eP.functor.obj U')) := by
    have hEq : j ''ᵁ (j ⁻¹ᵁ U') = U' := by
      apply Opens.ext
      ext x
      simp only [Scheme.Hom.coe_image, Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hmem : x ∈ j.opensRange := by
          rw [Scheme.Opens.opensRange_ι]
          exact hx
        obtain ⟨y, rfl⟩ := hmem
        exact ⟨y, hx, rfl⟩
    have hObjEq : L_site.obj (F_site.obj (eP.functor.obj U')) = eP.functor.obj U' :=
      congrArg eP.functor.obj hEq
    refine ⟨(eqToIso hObjEq).inv, ?_, ?_⟩
    · exact eP.inverse.map_injective (Subsingleton.elim _ _)
    · exact eP.inverse.map_injective (Subsingleton.elim _ _)
  have hGeoBi : Function.Bijective
      ((fZ.geometric.adj.unit.app
        ((SheafOfModules.toSheaf _ ⋙ sheafCompose JP (forget AddCommGrpCat.{u + 1})).obj M)).hom.app
        (op (eP.functor.obj U'))) := by
    let X := (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
      sheafCompose JP (forget AddCommGrpCat.{u + 1})).obj M
    let αGeo : fZ.geometric.L ≅ L_site.sheafPushforwardContinuous (Type (u + 1)) JT JP :=
      Adjunction.leftAdjointUniq fZ.geometric.adj adj_sh
    refine unitBijectiveOfAdjIsoTypesAux adj_sh fZ.geometric.adj αGeo X (eP.functor.obj U') ?_
    have : IsIso ((adj_sh.unit.app X).hom.app (op (eP.functor.obj U'))) := by
      change IsIso (X.obj.map (adj_site.counit.app (eP.functor.obj U')).op)
      infer_instance
    exact (isIso_iff_bijective _).mp this
  -- Step 2: `fZ.structureMap` is an isomorphism.
  have hStructIso : IsIso fZ.structureMap := by
    let A := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    let B := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let adj_ring := adj_site.sheafPushforwardContinuous (E := CommRingCat.{u + 1}) JT JP
    let adj_ringed := RingedToposMorphism.ringedInverseDirectAdjunction fZ.geometric
    let δ := Classical.choose (ringedDirectImage_precomposition F_site fZ.geometric rfl)
    let h : A ⟶ (F_site.sheafPushforwardContinuous CommRingCat.{u + 1} JP JT).obj B :=
      ⟨{ app := fun U => CommRingCat.ofHom
            (j.toLRSHom.c.app (eP.inverse.op.obj U)).hom.ulift
         naturality := by
           intro U V a
           ext s
           exact congrArg ULift.up (ConcreteCategory.congr_hom
             (j.toLRSHom.c.naturality (eP.inverse.op.map a)) s.down) }⟩
    let αRing : ringedInverseImage fZ.geometric ≅
        L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP :=
      (conjugateIsoEquiv adj_ring adj_ringed).symm δ
    have hfac : fZ.structureMap = αRing.hom.app A ≫ (adj_ring.homEquiv A B).symm h := by
      have hconj_eq : conjugateIsoEquiv adj_ring adj_ringed αRing = δ :=
        (conjugateIsoEquiv adj_ring adj_ringed).apply_symm_apply δ
      have hunit : adj_ringed.unit.app A ≫
          (ringedDirectImage fZ.geometric).map (αRing.hom.app A) =
          adj_ring.unit.app A ≫ δ.hom.app ((L_site.sheafPushforwardContinuous _ JT JP).obj A) := by
        have h1 := Stacks.Mates.unit_comp_conjugateIsoEquiv_inv_app adj_ring adj_ringed αRing A
        rw [hconj_eq] at h1
        have h2 := congrArg (fun m => m ≫ δ.hom.app ((ringedInverseImage fZ.geometric).obj A) ≫
            (ringedDirectImage fZ.geometric).map (αRing.hom.app A)) h1
        rw [Category.assoc, Iso.inv_hom_id_app_assoc] at h2
        rw [h2, Category.assoc, ← δ.hom.naturality (αRing.hom.app A),
          ← Category.assoc ((F_site.sheafPushforwardContinuous _ JP JT).map _),
          ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
      apply (adj_ringed.homEquiv A B).injective
      have hLHS : (adj_ringed.homEquiv A B) fZ.structureMap = h ≫ δ.hom.app B :=
        (adj_ringed.homEquiv A B).apply_symm_apply (h ≫ δ.hom.app B)
      rw [hLHS, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hunit,
        Category.assoc, ← δ.hom.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit,
        Equiv.apply_symm_apply]
    have hAdjIso : IsIso ((adj_ring.homEquiv A B).symm h) := by
      have hAppIso : ∀ W, IsIso (((adj_ring.homEquiv A B).symm h).hom.app W) := fun W => by
        rw [Adjunction.homEquiv_symm_apply]
        have hUnitW : IsIso (adj_site.unit.app W.unop) := by
          have hObjEq : W.unop = F_site.obj (L_site.obj W.unop) :=
            congrArg eT.functor.obj (j.preimage_image_eq (eT.inverse.obj W.unop)).symm
          refine ⟨(eqToIso hObjEq).inv,
            eT.inverse.map_injective (Subsingleton.elim _ _),
            eT.inverse.map_injective (Subsingleton.elim _ _)⟩
        have hCounitW : IsIso ((adj_ring.counit.app B).hom.app W) := by
          change IsIso (B.obj.map (adj_site.unit.app W.unop).op)
          infer_instance
        have hMapW : IsIso (((L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP).map h).hom.app W) := by
          let V : T.Opens := eT.inverse.obj W.unop
          have hjIso : IsIso (j.app (j ''ᵁ V)) := by
            have h2 : IsIso ((j.appIso V).inv ≫ j.app (j ''ᵁ V)) := by
              rw [j.appIso_inv_app V]
              infer_instance
            exact IsIso.of_isIso_comp_left (j.appIso V).inv (j.app (j ''ᵁ V))
          change IsIso (CommRingCat.ofHom (j.app (j ''ᵁ V)).hom.ulift)
          let eV : Γ(P, j ''ᵁ V) ≅ Γ(T, j ⁻¹ᵁ (j ''ᵁ V)) := asIso (j.app (j ''ᵁ V))
          refine ⟨CommRingCat.ofHom eV.inv.hom.ulift, ?_, ?_⟩
          · ext x
            exact ConcreteCategory.congr_hom eV.hom_inv_id x.down
          · ext x
            exact ConcreteCategory.congr_hom eV.inv_hom_id x.down
        change IsIso ((((L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP).map h).hom.app W) ≫
          (adj_ring.counit.app B).hom.app W)
        infer_instance
      have : IsIso ((sheafToPresheaf JT CommRingCat.{u + 1}).map ((adj_ring.homEquiv A B).symm h)) :=
        NatIso.isIso_of_isIso_app ((adj_ring.homEquiv A B).symm h).hom
      exact isIso_of_reflects_iso ((adj_ring.homEquiv A B).symm h)
        (sheafToPresheaf JT CommRingCat.{u + 1})
    rw [hfac]
    infer_instance
  have hres := modulePullbackUnitBijectiveOfIsoRingMapAndGeoAux
    (zariskiLiftedRingedToposMorphism.{u, u + 1} U'.ι) hStructIso M
    (AsSmall.equiv.functor.obj U') hGeoBi
  exact hres

/-- Every étale chart `W` of `schemeStack P` has at most one morphism to the
chart object `Z` of an open immersion `U'.ι : U'.toScheme ⟶ P`. -/
private theorem openImmersionChartSubterminalAux (P : Scheme.{u}) (U' : P.Opens)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap U'.ι)) :
    let Y := (schemeStack P).toSchPseudofunctor
    let Z : AlgebraicSpaceEtaleObject Y :=
      { V := AlgSpace.ofScheme.obj U'.toScheme
        v := schemeStackMap U'.ι
        isEtale := hx }
    ∀ W : AlgebraicSpaceEtaleObject Y, Subsingleton (W ⟶ Z) := by
  intro Y Z W
  have hsubHom : ∀ (C : Scheme.{u}ᵒᵖ) (M₁ M₂ : Y.obj ⟨C⟩), Subsingleton (M₁ ⟶ M₂) :=
    fun _ M₁ M₂ => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M₁).down ⟶ (show ULift (Discrete _) from M₂).down))
  refine ⟨fun (g₁ g₂ : EtaleSiteHom W Z) => ?_⟩
  have hφ : g₁.φ = g₂.φ := by
    apply ObjectProperty.hom_ext
    ext B x
    have hIso := (g₁.α B x).symm ≪≫ g₂.α B x
    have hEq : g₁.φ.hom.app B x ≫ U'.ι = g₂.φ.hom.app B x ≫ U'.ι :=
      Discrete.eq_of_hom hIso.hom
    exact (cancel_mono U'.ι).mp hEq
  cases g₁ with | mk φ₁ iso₁ =>
  cases g₂ with | mk φ₂ iso₂ =>
  dsimp at hφ
  subst hφ
  exact EtaleSiteHom.ext_α rfl (fun B x => heq_of_eq (@Subsingleton.elim _ (hsubHom B _ _) _ _))

/-- If the unit of `adj₁` at `Q` is bijective on sections over `Z` and the unit
of `adj₂` at `L₁ Q` is an isomorphism, then the unit of `adj₁.comp adj₂` at `Q`
is bijective on sections over `Z`. -/
private theorem adjCompUnitBijectiveAux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    {𝒟 ℰ : Type*} [Category.{w} 𝒟] [Category.{w} ℰ]
    {L₁ : SheafOfModules.{w} R ⥤ 𝒟} {R₁ : 𝒟 ⥤ SheafOfModules.{w} R}
    {L₂ : 𝒟 ⥤ ℰ} {R₂ : ℰ ⥤ 𝒟}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (Q : SheafOfModules.{w} R) (Z : C)
    (h₁ : Function.Bijective ((adj₁.unit.app Q).val.app (op Z)))
    (h₂ : IsIso (adj₂.unit.app (L₁.obj Q))) :
    Function.Bijective (((adj₁.comp adj₂).unit.app Q).val.app (op Z)) := by
  have : IsIso (R₁.map (adj₂.unit.app (L₁.obj Q))) := Functor.map_isIso R₁ _
  have hR₂ : Function.Bijective ((R₁.map (adj₂.unit.app (L₁.obj Q))).val.app (op Z)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      ((SheafOfModules.evaluation R (op Z)).map_isIso (R₁.map (adj₂.unit.app (L₁.obj Q))))
  have heq : (((adj₁.comp adj₂).unit.app Q).val.app (op Z) : _ → _) =
      (R₁.map (adj₂.unit.app (L₁.obj Q))).val.app (op Z) ∘ (adj₁.unit.app Q).val.app (op Z) := by
    rw [Adjunction.comp_unit_app]
    funext x
    rfl
  rw [heq]
  exact hR₂.comp h₁

/-- Part 2 (étale): for an open subset `U'` of `P`, the module
pullback–direct image adjunction unit along `inducedEtaleRingedToposMorphism (schemeStackMap U'.ι)`
is bijective on sections over the étale chart `G.obj U'`. -/
private theorem etaleOpenImmersionUnitBijectiveAux (P : Scheme.{u}) (U' : P.Opens)
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))) :
    let hP : IsDeligneMumford (schemeStack P) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hT : IsDeligneMumford (schemeStack U'.toScheme) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U'.toScheme)
    let chartP := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
      chartP.v chartP.isEtale
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack U'.toScheme).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (schemeStackMap U'.ι) hP hT)).unit.app Q).val.app
        (op (G.obj U'))) := by
  intro hP hT chartP G
  let Y := (schemeStack P).toSchPseudofunctor
  let K := etaleTopology Y
  let R := structureSheafCommRing Y
  have hjEt : Etale U'.ι := inferInstance
  let Zobj := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk U'.ι)).object
  have hx : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap U'.ι) := Zobj.isEtale
  let Z : AlgebraicSpaceEtaleObject Y :=
    { V := AlgSpace.ofScheme.obj U'.toScheme
      v := schemeStackMap U'.ι
      isEtale := hx }
  have hSub : ∀ W : AlgebraicSpaceEtaleObject Y, Subsingleton (W ⟶ Z) :=
    openImmersionChartSubterminalAux P U' hx
  obtain ⟨eGeo⟩ := chartEtaleSliceInverseImageRestriction hP (schemeStackMap U'.ι) hx
  obtain ⟨rEt, eEt, hStructure, hMod⟩ := chartEtaleSliceProjection (schemeStackMap U'.ι) hx
  have eComposite := eGeo ≪≫ Functor.isoWhiskerRight eEt.symm _
  obtain ⟨vA, sq, _, ⟨hv⟩⟩ :=
    chartEtaleSliceTransport hP (schemeStackMap U'.ι) hx (sliceChartDense hP Z)
      rEt eEt eComposite hStructure hMod
  have hrStructIso : IsIso rEt.structureMap := by
    have hCompIso : IsIso ((sheafCompose (K.over Z) (forget CommRingCat.{u + 1})).map rEt.structureMap) := by
      have h1 : IsIso ((RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
          (sheafCompose (K.over Z) (forget CommRingCat.{u + 1})).map rEt.structureMap) := by
        rw [hStructure]
        exact NatIso.isIso_app_of_isIso eEt.hom _
      exact IsIso.of_isIso_comp_left
        ((RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R) _
    have hAppIso : ∀ W, IsIso (rEt.structureMap.hom.app W) := fun W => by
      have hW : IsIso ((forget CommRingCat.{u + 1}).map (rEt.structureMap.hom.app W)) :=
        NatIso.isIso_app_of_isIso
          (((sheafCompose (K.over Z) (forget CommRingCat.{u + 1})).map rEt.structureMap).hom) W
      exact isIso_of_reflects_iso (rEt.structureMap.hom.app W) (forget CommRingCat.{u + 1})
    have : IsIso ((sheafToPresheaf (K.over Z) CommRingCat.{u + 1}).map rEt.structureMap) :=
      NatIso.isIso_of_isIso_app rEt.structureMap.hom
    exact isIso_of_reflects_iso rEt.structureMap (sheafToPresheaf (K.over Z) CommRingCat.{u + 1})
  have hrGeoBi : Function.Bijective
      ((rEt.geometric.adj.unit.app
        ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q)).hom.app (op Z)) := by
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q
    exact unitBijectiveOfAdjIsoTypesAux
      ((Over.forget Z).sheafAdjunctionCocontinuous (Type (u + 1)) (K.over Z) K)
      rEt.geometric.adj eEt X Z
      (subterminalOverGeometricUnitBijectiveAux K Z hSub X)
  have hrUnitBi := modulePullbackUnitBijectiveOfIsoRingMapAndGeoAux rEt hrStructIso Q Z hrGeoBi
  have hNormalEquiv :
      (normalChartSliceModules hP
        { V := AlgSpace.ofScheme.obj U'.toScheme, v := schemeStackMap U'.ι, isEtale := hx }).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hP _
  let adj_rEt := Sheaf.modulePullbackDirectImageAdjunction _ _ rEt
  let adj_vA := Sheaf.modulePullbackDirectImageAdjunction _ _ vA
  have hvUnitIso :=
    Stacks.SheafOfModules.isIso_unit_app_of_isoFullyFaithful
      adj_vA hv.symm hNormalEquiv.full hNormalEquiv.faithful
      ((Sheaf.modulePullback _ _ rEt).obj Q)
  have hCompBi := adjCompUnitBijectiveAux adj_rEt adj_vA Q Z hrUnitBi hvUnitIso
  let eZ : Z ≅ G.obj U' := eqToIso (rfl : Z = schemeEtaleObj P U'.ι) ≪≫ zariskiIsoG P U'
  have hIsoBi : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R₀ : Sheaf J RingCat.{u + 1}} {M N : SheafOfModules.{u + 1} R₀} (f : M ⟶ N)
      {A B : C} (e : A ≅ B),
      Function.Bijective (f.val.app (op A)) → Function.Bijective (f.val.app (op B)) :=
    fun {_ _ _ _ _ _} f {_ _} e hA =>
      Stacks.CategoryTheory.Presheaf.bijective_app_of_iso
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map f.val)
          (forget AddCommGrpCat.{u + 1}))
        e.symm hA
  refine hIsoBi _ eZ ?_
  refine unitBijectiveOfAdjIsoModulesAux (adj_rEt.comp adj_vA) _
    (Sheaf.modulePullbackTwoIso.{u + 1} sq ≪≫ Sheaf.modulePullbackCompIso.{u + 1} rEt vA) Q Z ?_
  exact hCompBi

/-- For any scheme `P` and open subset `U'`, the module pullback–direct image
adjunction units along both the lifted Zariski open immersion `U'.ι` and the
induced étale open immersion `schemeStackMap U'.ι` are bijective on sections
over `U'` and `G.obj U'` respectively. -/
@[blueprint "open_immersion_etale_zariski_unit_bijective"]
theorem openImmersionEtaleZariskiUnitBijective (P : Scheme.{u}) (U' : P.Opens) :
    (∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)),
      Function.Bijective
        (((Sheaf.modulePullbackDirectImageAdjunction
            (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
            (zariskiLiftedCommRingSheaf.{u, u + 1} U'.toScheme).1
            (zariskiLiftedRingedToposMorphism.{u, u + 1} U'.ι)).unit.app M).val.app
          (op (AsSmall.equiv.functor.obj U')))) ∧
    (∀ (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))),
      let hP : IsDeligneMumford (schemeStack P) :=
        algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hT : IsDeligneMumford (schemeStack U'.toScheme) :=
        algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U'.toScheme)
      let chartP := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
      let G := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        chartP.v chartP.isEtale
      Function.Bijective
        (((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
            (structureSheafCommRing (schemeStack U'.toScheme).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism (schemeStackMap U'.ι) hP hT)).unit.app Q).val.app
          (op (G.obj U')))) :=
  ⟨fun M => zariskiOpenImmersionUnitBijectiveAux P U' M,
   fun Q => etaleOpenImmersionUnitBijectiveAux P U' Q⟩

end HodgeAtoms.SchemeEtaleZariski
