module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Continuous
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_total_left_pullback_qc_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.finite_product_comm_ring_object_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_direct_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.ChangeBaseCrystals
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.WeilDeRham.KunnethPullbackLeg
import Mathlib.CategoryTheory.Adjunction.Unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring

public section
namespace HodgeAtoms.Stack

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Transport of commutative ring sheaves along restriction of sheaves of sets
along a continuous functor is restriction of commutative ring sheaves: both
sides have the sections and pointwise operations of the original sheaf. -/
noncomputable def transportAlongPushforwardIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] (A : Sheaf K CommRingCat.{w}) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesFiniteProducts (F.sheafPushforwardContinuous (Type w) J K) :=
      inferInstance
    letI : (F.sheafPushforwardContinuous (Type w) J K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    ((Sheaf.sheafCommRingEquivCommRingObj K).functor ⋙
      (finiteProductCommRingObjectTransport.1 (Sheaf K (Type w)) (Sheaf J (Type w))
        (F.sheafPushforwardContinuous (Type w) J K)).1 ⋙
      (Sheaf.sheafCommRingEquivCommRingObj J).inverse).obj A ≅
    (F.sheafPushforwardContinuous CommRingCat.{w} J K).obj A := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts (F.sheafPushforwardContinuous (Type w) J K) :=
    inferInstance
  letI : (F.sheafPushforwardContinuous (Type w) J K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hμ : ∀ (X Y : Sheaf K (Type w)) (U : Cᵒᵖ)
      (x : X.obj.obj (F.op.obj U)) (y : Y.obj.obj (F.op.obj U)),
      (Functor.LaxMonoidal.μ (F.sheafPushforwardContinuous (Type w) J K) X Y).hom.app U
          (x, y) = (x, y) := by
    intro X Y U x y
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_fst (F.sheafPushforwardContinuous (Type w) J K) X Y)) U) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_snd (F.sheafPushforwardContinuous (Type w) J K) X Y)) U) (x, y)
    exact Prod.ext h₁ h₂
  exact ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U => RingEquiv.toCommRingCatIso
      (R := (((Sheaf.sheafCommRingEquivCommRingObj K).functor ⋙
        (finiteProductCommRingObjectTransport.1 (Sheaf K (Type w)) (Sheaf J (Type w))
          (F.sheafPushforwardContinuous (Type w) J K)).1 ⋙
        (Sheaf.sheafCommRingEquivCommRingObj J).inverse).obj A).obj.obj U)
      (S := A.obj.obj (F.op.obj U))
      { Equiv.refl (A.obj.obj (F.op.obj U)) with
        map_mul' := fun x y => by
          let RA := (Sheaf.sheafCommRingEquivCommRingObj K).functor.obj A
          exact congrArg (fun p => ConcreteCategory.hom
            ((MonObj.mul (X := RA.X)).hom.app (F.op.obj U)) p) (hμ RA.X RA.X U x y)
        map_add' := fun x y => by
          let RA := (Sheaf.sheafCommRingEquivCommRingObj K).functor.obj A
          exact congrArg (fun p => ConcreteCategory.hom
            ((AddMonObj.add (X := RA.X)).hom.app (F.op.obj U)) p) (hμ RA.X RA.X U x y) })
    (by intros; ext; rfl))

/-- Forgetting the forward restriction comparison gives the identity map. -/
theorem transportAlongPushforwardIso_hom_forget
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] (A : Sheaf K CommRingCat.{w}) :
    (sheafCompose J (forget CommRingCat.{w})).map
      (transportAlongPushforwardIso F A).hom = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext W x
  rfl

/-- Forgetting the inverse restriction comparison gives the identity map. -/
theorem transportAlongPushforwardIso_inv_forget
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] (A : Sheaf K CommRingCat.{w}) :
    (sheafCompose J (forget CommRingCat.{w})).map
      (transportAlongPushforwardIso F A).inv = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext W x
  rfl

/-- Transport of the inverse-image ring sheaf along an isomorphism of the
geometric inverse image with restriction along a continuous functor. -/
@[blueprint "HodgeAtoms.Stack.ringedInverseImageIsoOfIso"]
noncomputable def ringedInverseImageIsoOfIso
    (f : GeometricMorphism J K) (F : D ⥤ C) [F.IsContinuous K J]
    (R : Sheaf J CommRingCat.{w})
    (hL : f.L ≅ F.sheafPushforwardContinuous (Type w) K J) :
    (Sheaf.ringedInverseImage f).obj R ≅
      (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj R := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : PreservesFiniteProducts (F.sheafPushforwardContinuous (Type w) K J) :=
    inferInstance
  letI : (F.sheafPushforwardContinuous (Type w) K J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  let N := (finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf J (Type w))
    (Sheaf K (Type w)) f.L (F.sheafPushforwardContinuous (Type w) K J) hL).1
  exact (Functor.isoWhiskerLeft (Sheaf.sheafCommRingEquivCommRingObj J).functor
    (Functor.isoWhiskerRight N (Sheaf.sheafCommRingEquivCommRingObj K).inverse)).app R ≪≫
    transportAlongPushforwardIso F R

/-- The ring comparison has the given set-level comparison on sections. -/
theorem ringedInverseImageIsoOfIso_hom_app
    (f : GeometricMorphism J K) (F : D ⥤ C) [F.IsContinuous K J]
    (R : Sheaf J CommRingCat.{w})
    (hL : f.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (U : Dᵒᵖ) (s : ((Sheaf.ringedInverseImage f).obj R).obj.obj U) :
    ((ringedInverseImageIsoOfIso f F R hL).hom.hom.app U) s =
      (hL.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app U s := by
  rfl

/-- Transport of the direct-image ring sheaf along an isomorphism of the
geometric direct image with restriction along a continuous functor. -/
private noncomputable def ringedDirectImageIsoOfIso
    (f : GeometricMorphism J K) (G : C ⥤ D) [G.IsContinuous J K]
    (S : Sheaf K CommRingCat.{w})
    (hR : f.R ≅ G.sheafPushforwardContinuous (Type w) J K) :
    (Sheaf.ringedDirectImage f).obj S ≅
      (G.sheafPushforwardContinuous CommRingCat.{w} J K).obj S := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  letI : PreservesFiniteProducts (G.sheafPushforwardContinuous (Type w) J K) :=
    inferInstance
  letI : (G.sheafPushforwardContinuous (Type w) J K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  let N := (finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf K (Type w))
    (Sheaf J (Type w)) f.R (G.sheafPushforwardContinuous (Type w) J K) hR).1
  exact (Functor.isoWhiskerLeft (Sheaf.sheafCommRingEquivCommRingObj K).functor
    (Functor.isoWhiskerRight N (Sheaf.sheafCommRingEquivCommRingObj J).inverse)).app S ≪≫
    transportAlongPushforwardIso G S

/-- The module direct image along `T` is the module pushforward along the
transported direct-image ring map, when the geometric direct image is
restriction along `G`. The isomorphism is induced on underlying
sheaves of types by `hR`, checking addition and scalars by product
projections. -/
@[blueprint "HodgeAtoms.Stack.moduleDirectImageIsoPushforward"]
noncomputable def moduleDirectImageIsoPushforward
    (G : C ⥤ D) [G.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (T : Sheaf.RingedToposMorphism R S)
    (hR : T.geometric.R ≅ G.sheafPushforwardContinuous (Type w) J K)
    (isoDir : (Sheaf.ringedDirectImage T.geometric).obj S ≅
      (G.sheafPushforwardContinuous CommRingCat.{w} J K).obj S)
    (hIsoDirSec : ∀ (U : Cᵒᵖ)
      (s : ((Sheaf.ringedDirectImage T.geometric).obj S).obj.obj U),
      (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom).hom.app U) s =
        (hR.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app U s) :
    Sheaf.moduleDirectImage T ≅ SheafOfModules.pushforward.{w}
      ((Sheaf.moduleDirectImageRingMap T ≫
        (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom :
        ringCatSheaf R ⟶ (G.sheafPushforwardContinuous RingCat.{w} J K).obj
          (ringCatSheaf S))) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let ψ' : ringCatSheaf R ⟶
      (G.sheafPushforwardContinuous RingCat.{w} J K).obj (ringCatSheaf S) :=
    Sheaf.moduleDirectImageRingMap T ≫
      (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let X : Sheaf K (Type w) := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let SR : Sheaf K (Type w) := (sheafCompose K (forget CommRingCat.{w})).obj S
    letI : AddGrpObj X := Sheaf.moduleSheafAdditiveObject S M
    letI : CommRingObj SR :=
      ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj S).commRingObj
    let a : SR ⊗ X ⟶ X := Sheaf.moduleSheafScalarAction S M
    letI : PreservesLimitsOfSize.{0, 0} T.geometric.R :=
      T.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts T.geometric.R := inferInstance
    letI : T.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts _
    have keyμ : ∀ (U : Cᵒᵖ) (Z₁ Z₂ : Sheaf K (Type w))
        (x : (T.geometric.R.obj Z₁).obj.obj U) (y : (T.geometric.R.obj Z₂).obj.obj U),
        (hR.hom.app (Z₁ ⊗ Z₂)).hom.app U
            ((Functor.LaxMonoidal.μ T.geometric.R Z₁ Z₂).hom.app U (x, y)) =
          ((hR.hom.app Z₁).hom.app U x, (hR.hom.app Z₂).hom.app U y) := by
      intro U Z₁ Z₂ x y
      have hfst : (T.geometric.R.map (fst Z₁ Z₂)).hom.app U
          ((Functor.LaxMonoidal.μ T.geometric.R Z₁ Z₂).hom.app U (x, y)) = x :=
        ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
          (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst T.geometric.R Z₁ Z₂)) U)
          (x, y)
      have hsnd : (T.geometric.R.map (snd Z₁ Z₂)).hom.app U
          ((Functor.LaxMonoidal.μ T.geometric.R Z₁ Z₂).hom.app U (x, y)) = y :=
        ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
          (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd T.geometric.R Z₁ Z₂)) U)
          (x, y)
      have hn1 := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (hR.hom.naturality (fst Z₁ Z₂))) U)
        ((Functor.LaxMonoidal.μ T.geometric.R Z₁ Z₂).hom.app U (x, y))
      have hn2 := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (hR.hom.naturality (snd Z₁ Z₂))) U)
        ((Functor.LaxMonoidal.μ T.geometric.R Z₁ Z₂).hom.app U (x, y))
      exact Prod.ext (hn1.symm.trans (congrArg _ hfst)) (hn2.symm.trans (congrArg _ hsnd))
    have hsecInvHom : ∀ (U : Cᵒᵖ) (z : (T.geometric.R.obj X).obj.obj U),
        (hR.inv.app X).hom.app U ((hR.hom.app X).hom.app U z) = z :=
      fun U z => ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (NatTrans.congr_app hR.hom_inv_id X)) U) z
    have hsecHomInv : ∀ (U : Cᵒᵖ) (z : ((G.sheafPushforwardContinuous (Type w) J K).obj X).obj.obj U),
        (hR.hom.app X).hom.app U ((hR.inv.app X).hom.app U z) = z :=
      fun U z => ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (NatTrans.congr_app hR.inv_hom_id X)) U) z
    have hAddHom : ∀ (U : Cᵒᵖ)
        (x y : ((Sheaf.moduleDirectImage T).obj M).val.obj U),
        (hR.hom.app X).hom.app U (x + y) =
          (show ((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U
            from (hR.hom.app X).hom.app U x) +
          (show ((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U
            from (hR.hom.app X).hom.app U y) := by
      intro U x y
      have hnat := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (hR.hom.naturality (AddMonObj.add (X := X)))) U)
        ((Functor.LaxMonoidal.μ T.geometric.R X X).hom.app U (x, y))
      exact hnat.trans (congrArg (fun t =>
        ((G.sheafPushforwardContinuous (Type w) J K).map
          (AddMonObj.add (X := X))).hom.app U t) (keyμ U X X x y))
    letI : ∀ U : Cᵒᵖ, Module ((ringCatSheaf R).obj.obj U)
        (((Sheaf.moduleDirectImage T).obj M).val.obj U) :=
      fun U => ModuleCat.isModule _
    letI : ∀ U : Cᵒᵖ, Module ((ringCatSheaf R).obj.obj U)
        (((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U) :=
      fun U => ModuleCat.isModule _
    have hSmulHom : ∀ (U : Cᵒᵖ) (r : (ringCatSheaf R).obj.obj U)
        (x : ((Sheaf.moduleDirectImage T).obj M).val.obj U),
        (hR.hom.app X).hom.app U (r • x) =
          r • (show ((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U
            from (hR.hom.app X).hom.app U x) := by
      intro U r x
      have hnat := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (hR.hom.naturality a)) U)
        ((Functor.LaxMonoidal.μ T.geometric.R SR X).hom.app U
          ((Sheaf.moduleDirectImageRingMap T).hom.app U r, x))
      have hsmulMD : ∀ (U : Cᵒᵖ) (r : (ringCatSheaf R).obj.obj U)
          (x : ((Sheaf.moduleDirectImage T).obj M).val.obj U),
          r • x = (((Functor.LaxMonoidal.μ T.geometric.R SR X) ≫
            T.geometric.R.map a).hom.app U
            ((Sheaf.moduleDirectImageRingMap T).hom.app U r, x)) := by
        intro U r x
        have h := Sheaf.moduleDirectImageOverDirectImageRing_smul_app T M U
          ((Sheaf.moduleDirectImageRingMap T).hom.app U r) x
        rw [Sheaf.moduleDirectImageRingMap_def] at h ⊢
        exact h.symm
      have hstep1 : (hR.hom.app X).hom.app U (r • x) =
          (hR.hom.app X).hom.app U
            (((Functor.LaxMonoidal.μ T.geometric.R SR X) ≫ T.geometric.R.map a).hom.app U
              ((Sheaf.moduleDirectImageRingMap T).hom.app U r, x)) :=
        congrArg (fun t => (hR.hom.app X).hom.app U t) (hsmulMD U r x)
      exact hstep1.trans (hnat.trans
        ((congrArg (fun t => ((G.sheafPushforwardContinuous (Type w) J K).map
            a).hom.app U t)
          (keyμ U SR X ((Sheaf.moduleDirectImageRingMap T).hom.app U r) x)).trans
          (congrArg (fun t => a.hom.app (G.op.obj U)
            (t, (hR.hom.app X).hom.app U x))
            (hIsoDirSec U ((Sheaf.moduleDirectImageRingMap T).hom.app U r)).symm)))
    have hinj : ∀ U : Cᵒᵖ, Function.Injective
        (fun z : ((Sheaf.moduleDirectImage T).obj M).val.obj U =>
          (hR.hom.app X).hom.app U z) :=
      fun U => Function.LeftInverse.injective (g := fun z => (hR.inv.app X).hom.app U z)
        (fun z => hsecInvHom U z)
    have hpres : ((Sheaf.moduleDirectImage T).obj M).val ≅
        ((SheafOfModules.pushforward.{w} ψ').obj M).val := {
      hom := {
        app := fun U => @ModuleCat.ofHom ((ringCatSheaf R).obj.obj U) _
            (((Sheaf.moduleDirectImage T).obj M).val.obj U)
            (((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U) _
            (ModuleCat.isModule _) _ (ModuleCat.isModule _) {
          toFun := fun x => (hR.hom.app X).hom.app U x
          map_add' := fun x y => hAddHom U x y
          map_smul' := fun r x => hSmulHom U r x }
        naturality := by
          intro U V g
          ext x
          exact ConcreteCategory.congr_hom (CC := fun X => X)
            ((hR.hom.app X).hom.naturality g) x }
      inv := {
        app := fun U => @ModuleCat.ofHom ((ringCatSheaf R).obj.obj U) _
            (((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U)
            (((Sheaf.moduleDirectImage T).obj M).val.obj U) _
            (ModuleCat.isModule _) _ (ModuleCat.isModule _) {
          toFun := fun x => (hR.inv.app X).hom.app U x
          map_add' := fun x y => hinj U
            ((hsecHomInv U (x + y)).trans
              ((congrArg₂ (fun (a b : ((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U) =>
                  a + b) (hsecHomInv U x).symm (hsecHomInv U y).symm).trans
                (hAddHom U ((hR.inv.app X).hom.app U x)
                  ((hR.inv.app X).hom.app U y)).symm))
          map_smul' := fun r x => hinj U
            ((hsecHomInv U (r • x)).trans
              ((congrArg (fun t : ((SheafOfModules.pushforward.{w} ψ').obj M).val.obj U =>
                  r • t) (hsecHomInv U x).symm).trans
                (hSmulHom U r ((hR.inv.app X).hom.app U x)).symm)) }
        naturality := by
          intro U V g
          ext x
          exact ConcreteCategory.congr_hom (CC := fun X => X)
            ((hR.inv.app X).hom.naturality g) x }
      hom_inv_id := by
        ext U : 1
        ext x
        exact hsecInvHom U x
      inv_hom_id := by
        ext U : 1
        ext x
        exact hsecHomInv U x }
    exact {
      hom := { val := hpres.hom }
      inv := { val := hpres.inv }
      hom_inv_id := congrArg (fun τ =>
        ({ val := τ } : (Sheaf.moduleDirectImage T).obj M ⟶
          (Sheaf.moduleDirectImage T).obj M)) hpres.hom_inv_id
      inv_hom_id := congrArg (fun τ =>
        ({ val := τ } : ((SheafOfModules.pushforward.{w} ψ').obj M) ⟶
          ((SheafOfModules.pushforward.{w} ψ').obj M))) hpres.inv_hom_id }
  · intro M N f
    ext U x
    have hmap : ((Sheaf.moduleDirectImage T).map f).val.app U x =
        (T.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map f)).hom.app U x :=
      Sheaf.moduleDirectImage_map_app T f U x
    exact (congrArg (fun t => (hR.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app U t) hmap).trans
      (ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (hR.hom.naturality
          ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).map f))) U) x)

/-- If `T` is a ringed-topos morphism between ringed sites in universe `w`
satisfying the site hypotheses of `stacks08F4TotalLeftPullbackQcEquivalence`,
`e : C ≌ D` is a site equivalence with continuous and cocontinuous functor and
inverse, both left adjoints, continuous on slices, the geometric inverse image
of `T` is naturally isomorphic to restriction along `e.inverse`, and the
structure map of `T` is invertible, then the total left pullback along `T` is
the functor of a derived equivalence preserving and reflecting
quasi-coherence of homology. -/
@[blueprint "stacks_08F4_ringed_site_equivalence"]
theorem stacks08F4RingedSiteEquivalence
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [HasPullbacks C] [HasPullbacks D]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (e : C ≌ D)
    [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]
    [e.functor.IsCocontinuous J K] [e.inverse.IsCocontinuous K J]
    [e.functor.IsLeftAdjoint] [e.inverse.IsLeftAdjoint]
    [∀ X : C, (Over.post (X := X) e.functor).IsContinuous (J.over X) (K.over _)]
    [∀ X : D, (Over.post (X := X) e.inverse).IsContinuous (K.over X) (J.over _)]
    (T : Sheaf.RingedToposMorphism R S)
    (hL : T.geometric.L ≅ e.inverse.sheafPushforwardContinuous (Type w) K J)
    [IsIso T.structureMap]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    ∃ Θ : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)) ≌
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)),
      Nonempty (Θ.functor ≅ Sheaf.ringedToposTotalLeftPullback R S T) ∧
      ∀ (M : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) (j : ℤ),
        SheafOfModules.isQuasicoherent (ringCatSheaf R)
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) j).obj M) ↔
          SheafOfModules.isQuasicoherent (ringCatSheaf S)
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) j).obj
              (Θ.functor.obj M)) := by
  letI : e.symm.functor.IsContinuous K J := (inferInstance : e.inverse.IsContinuous K J)
  letI : e.symm.inverse.IsContinuous J K := (inferInstance : e.functor.IsContinuous J K)
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let adjL := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction T.geometric
  let adjRestComm : e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J ⊣
      e.functor.sheafPushforwardContinuous CommRingCat.{w} J K :=
    Adjunction.sheafPushforwardContinuous e.symm.toAdjunction K J
  let adjRestType : e.inverse.sheafPushforwardContinuous (Type w) K J ⊣
      e.functor.sheafPushforwardContinuous (Type w) J K :=
    Adjunction.sheafPushforwardContinuous e.symm.toAdjunction K J
  let hLcomm := ringedInverseImageIsoOfIso T.geometric e.inverse R hL
  let hLcommF : Sheaf.ringedInverseImage T.geometric ≅
      e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J :=
    NatIso.ofComponents (fun A => ringedInverseImageIsoOfIso T.geometric e.inverse A hL)
      (by
        intro X Y g
        apply Sheaf.hom_ext
        ext U s
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
            (hL.hom.naturality ((Sheaf.sheafCommRingEquivCommRingObj J).functor.map g).hom)) U) s)
  have hLcommHomEq : hLcommF.hom.app R = hLcomm.hom := rfl
  have hLcommInvEq : hLcommF.inv.app R = hLcomm.inv := rfl
  let adjTrans := adjRestComm.ofNatIsoLeft hLcommF.symm
  let hRcomm : Sheaf.ringedDirectImage T.geometric ≅
      e.functor.sheafPushforwardContinuous CommRingCat.{w} J K :=
    Adjunction.rightAdjointUniq adjL adjTrans
  let hR : T.geometric.R ≅ e.functor.sheafPushforwardContinuous (Type w) J K :=
    Adjunction.rightAdjointUniq T.geometric.adj (adjRestType.ofNatIsoLeft hL.symm)
  let isoDir := ringedDirectImageIsoOfIso T.geometric e.functor S hR
  have hIsoDirSec : ∀ (U : Cᵒᵖ)
      (s : ((Sheaf.ringedDirectImage T.geometric).obj S).obj.obj U),
      (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom).hom.app U) s =
        (hR.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app U s := by
    intro U s
    rfl
  have hAsec : ∀ (U : Cᵒᵖ)
      (t : ((T.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)).obj.obj U)),
      (adjRestType.unit.app (T.geometric.R.obj
          ((sheafCompose K (forget CommRingCat.{w})).obj S))).hom.app U t =
        ((adjRestComm.unit.app ((Sheaf.ringedDirectImage T.geometric).obj S)).hom.app U) t := by
    intro U t
    rw [Adjunction.sheafPushforwardContinuous_unit_app_hom_app,
      Adjunction.sheafPushforwardContinuous_unit_app_hom_app] <;> rfl
  have hBsec : ∀ (U : Dᵒᵖ)
      (t : ((e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).obj
        ((Sheaf.ringedDirectImage T.geometric).obj S)).obj.obj U),
      ((hLcommF.inv.app ((Sheaf.ringedDirectImage T.geometric).obj S)).hom.app U) t =
        (hL.inv.app (T.geometric.R.obj
          ((sheafCompose K (forget CommRingCat.{w})).obj S))).hom.app U t := by
    intro U t
    rfl
  have hCsec : ∀ (U : Dᵒᵖ)
      (t : (((Sheaf.ringedInverseImage T.geometric).obj
        ((Sheaf.ringedDirectImage T.geometric).obj S)).obj.obj U)),
      ((adjL.counit.app S).hom.app U) t =
        (T.geometric.adj.counit.app
          ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app U t := by
    intro U t
    simp [adjL, Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction,
      finiteProductCommRingObjectTransport, Sheaf.sheafCommRingEquivCommRingObj]
    have hid : ObjectProperty.homMk (𝟙 (T.geometric.R.obj
        ((sheafCompose K (forget CommRingCat.{w})).obj S)).obj) = 𝟙 _ := rfl
    simp only [hid]
    have hmapid : T.geometric.L.map (𝟙 (T.geometric.R.obj
        ((sheafCompose K (forget CommRingCat.{w})).obj S))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id T.geometric.L _
    simp only [hmapid] <;> rfl
  have hisoDirEq : isoDir.hom = hRcomm.hom.app S := by
    apply Sheaf.hom_ext
    ext U s
    show (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom).hom.app U) s =
      (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map (hRcomm.hom.app S)).hom.app U) s
    rw [hIsoDirSec]
    show (hR.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app U s =
      (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map (hRcomm.hom.app S)).hom.app U) s
    rw [show hR.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
        (adjRestType.ofNatIsoLeft hL.symm).unit.app
          (T.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ≫
          (e.functor.sheafPushforwardContinuous (Type w) J K).map
            (T.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S)) from
        Stacks.Mates.rightAdjointUniq_hom_app T.geometric.adj (adjRestType.ofNatIsoLeft hL.symm) _,
      show hRcomm.hom.app S =
        adjTrans.unit.app ((Sheaf.ringedDirectImage T.geometric).obj S) ≫
          (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map (adjL.counit.app S) from
        Stacks.Mates.rightAdjointUniq_hom_app adjL adjTrans S]
    simp only [adjL, adjTrans, Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app,
      Functor.whiskerRight_app]
    show (T.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app
        (e.functor.op.obj U)
        ((hL.inv.app (T.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S))).hom.app
          (e.functor.op.obj U)
          ((adjRestType.unit.app (T.geometric.R.obj
            ((sheafCompose K (forget CommRingCat.{w})).obj S))).hom.app U s)) =
      ((adjL.counit.app S).hom.app (e.functor.op.obj U))
        (((hLcommF.inv.app ((Sheaf.ringedDirectImage T.geometric).obj S)).hom.app
            (e.functor.op.obj U))
          (((adjRestComm.unit.app ((Sheaf.ringedDirectImage T.geometric).obj S)).hom.app U) s))
    simp only [hCsec]
    exact congrArg (fun t => (T.geometric.adj.counit.app
        ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app (e.functor.op.obj U) t)
      ((congrArg (fun t => (hL.inv.app (T.geometric.R.obj
          ((sheafCompose K (forget CommRingCat.{w})).obj S))).hom.app (e.functor.op.obj U) t)
        (hAsec U s)).trans (hBsec (e.functor.op.obj U) _).symm)
  let φCommIso : S ≅ (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).obj R :=
    (asIso T.structureMap).symm ≪≫ hLcomm
  have hφhom : φCommIso.hom = inv T.structureMap ≫ hLcomm.hom := rfl
  let ψComm : R ⟶ (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).obj S :=
    adjL.homEquiv R S T.structureMap ≫ isoDir.hom
  have hψcomm : ψComm = adjTrans.homEquiv R S T.structureMap := by
    have hmate := (Stacks.WeilDeRham.homEquiv_eq_homEquiv_comp_rightAdjointUniq adjL
      (adjRestComm.ofNatIsoLeft hLcommF.symm) R S T.structureMap).symm
    show adjL.homEquiv R S T.structureMap ≫ isoDir.hom =
      adjTrans.homEquiv R S T.structureMap
    rw [hisoDirEq]
    exact hmate
  have hT1 : ψComm ≫ (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map
        φCommIso.hom = adjRestComm.unit.app R := by
    have hunit : adjTrans.unit.app R = adjRestComm.unit.app R ≫
        (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map (hLcommF.inv.app R) := by
      have h := Adjunction.ofNatIsoLeft_unit adjRestComm hLcommF.symm
      have h2 := NatTrans.congr_app h R
      exact h2
    rw [hψcomm, hφhom, Adjunction.homEquiv_apply, hunit]
    simp [← Functor.map_comp, Category.assoc, hLcommInvEq]
  have hT2 : φCommIso.hom ≫
        (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).map ψComm ≫
        adjRestComm.counit.app S = 𝟙 S := by
    have hcou : (Sheaf.ringedInverseImage T.geometric).map
          (adjTrans.homEquiv R S T.structureMap) ≫ adjTrans.counit.app S =
        T.structureMap := by
      have h := Adjunction.homEquiv_symm_apply adjTrans R S
        (adjTrans.homEquiv R S T.structureMap)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    have hstep : φCommIso.hom ≫
          (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).map ψComm ≫
          adjRestComm.counit.app S =
        inv T.structureMap ≫ ((Sheaf.ringedInverseImage T.geometric).map ψComm ≫
          adjTrans.counit.app S) := by
      have hnat := hLcommF.hom.naturality ψComm
      rw [hLcommHomEq] at hnat
      have h2 : φCommIso.hom ≫
            (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).map ψComm ≫
            adjRestComm.counit.app S =
          inv T.structureMap ≫ (hLcomm.hom ≫
            (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).map ψComm) ≫
            adjRestComm.counit.app S := by
        rw [hφhom]
        simp only [Category.assoc]
      have hcounitapp : adjTrans.counit.app S =
          hLcommF.hom.app ((e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).obj S) ≫
            adjRestComm.counit.app S := by
        have h := Adjunction.ofNatIsoLeft_counit adjRestComm hLcommF.symm
        have h2 := NatTrans.congr_app h S
        exact h2
      rw [h2, ← hnat, hcounitapp]
      simp only [Category.assoc]
    rw [hstep, hψcomm, hcou]
    simp
  let φ : ringCatSheaf S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj
      (ringCatSheaf R) :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φCommIso.hom
  let ψ : ringCatSheaf R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj
      (ringCatSheaf S) :=
    (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map ψComm
  haveI : IsIso φCommIso.hom := φCommIso.isIso_hom
  haveI : IsIso φ := Functor.map_isIso _ _
  haveI : IsIso ψComm := by
    have h1 : IsIso (ψComm ≫ (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map
        φCommIso.hom) := by
      rw [hT1]
      infer_instance
    haveI : IsIso ((e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map
        φCommIso.hom) := Functor.map_isIso _ _
    exact IsIso.of_isIso_comp_right ψComm
      ((e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map φCommIso.hom)
  haveI : IsIso ψ := Functor.map_isIso _ _
  have hH1 : Functor.whiskerRight (NatTrans.op e.symm.counit) (ringCatSheaf R).obj =
      ψ.hom ≫ e.functor.op.whiskerLeft φ.hom := by
    refine NatTrans.ext (funext fun U => ?_)
    apply ConcreteCategory.hom_ext
    intro s
    have hsec : ((ψComm ≫ (e.functor.sheafPushforwardContinuous CommRingCat.{w} J K).map
        φCommIso.hom).hom.app U) s =
        ((adjRestComm.unit.app R).hom.app U) s := by
      rw [congrArg InducedCategory.Hom.hom hT1]
    rw [Adjunction.sheafPushforwardContinuous_unit_app_hom_app] at hsec
    show (ringCatSheaf R).obj.map (e.symm.counit.app U.unop).op s =
      φ.hom.app (e.functor.op.obj U) (ψ.hom.app U s)
    exact hsec.symm
  have hH2 : φ.hom ≫ e.inverse.op.whiskerLeft ψ.hom ≫
        Functor.whiskerRight (NatTrans.op e.symm.unit) (ringCatSheaf S).obj =
      𝟙 (ringCatSheaf S).obj := by
    refine NatTrans.ext (funext fun U => ?_)
    apply ConcreteCategory.hom_ext
    intro s
    have hsec : ((φCommIso.hom ≫
        (e.inverse.sheafPushforwardContinuous CommRingCat.{w} K J).map ψComm ≫
        adjRestComm.counit.app S).hom.app U) s = s := by
      have h := congrArg InducedCategory.Hom.hom hT2
      rw [h]
      rfl
    have hsec2 : (adjRestComm.counit.app S).hom.app U
        ((ψComm.hom.app (e.inverse.op.obj U)) ((φCommIso.hom).hom.app U s)) = s := hsec
    rw [Adjunction.sheafPushforwardContinuous_counit_app_hom_app] at hsec2
    have hsec := hsec2
    show (ringCatSheaf S).obj.map (e.symm.unit.app U.unop).op
        (ψ.hom.app (e.inverse.op.obj U) (φ.hom.app U s)) = s
    exact hsec
  let E := SheafOfModules.pushforwardPushforwardEquivalence e.symm φ ψ hH1 hH2
  haveI : E.functor.Additive := inferInstanceAs (SheafOfModules.pushforward.{w} φ).Additive
  have hψeq : ψ = Sheaf.moduleDirectImageRingMap T ≫
      (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map isoDir.hom := by
    show (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
        (adjL.homEquiv R S T.structureMap ≫ isoDir.hom) = _
    rw [Functor.map_comp, Sheaf.moduleDirectImageRingMap_def]
  have hmodDir : Sheaf.moduleDirectImage T ≅ SheafOfModules.pushforward.{w} ψ := by
    rw [hψeq]
    exact moduleDirectImageIsoPushforward e.functor T hR isoDir hIsoDirSec
  let adjPull := Sheaf.modulePullbackDirectImageAdjunction R S T
  let adjPush : SheafOfModules.pushforward.{w} φ ⊣ SheafOfModules.pushforward.{w} ψ :=
    SheafOfModules.pushforwardPushforwardAdj e.symm.toAdjunction φ ψ hH1 hH2
  have hPull : Sheaf.modulePullback R S T ≅ E.functor :=
    adjPull.leftAdjointUniq (adjPush.ofNatIsoRight hmodDir.symm)
  haveI : IsIso (SheafOfModules.unitToPushforwardObjUnit φ) :=
    Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit_of_isIso φ
  haveI : IsIso (SheafOfModules.unitToPushforwardObjUnit ψ) :=
    Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit_of_isIso ψ
  obtain ⟨Θ, hΘ1, -, hΘ3⟩ := stacks08F4TotalLeftPullbackQcEquivalence R S e φ ψ
    (asIso (SheafOfModules.unitToPushforwardObjUnit φ)).symm
    (asIso (SheafOfModules.unitToPushforwardObjUnit ψ)).symm
    E (Iso.refl _) (Iso.refl _) T hPull
  exact ⟨Θ, hΘ1, hΘ3⟩

end HodgeAtoms.Stack
