module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import Mathlib.Algebra.Category.Ring.Limits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Adjunction
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The structure sheaf of the lifted scheme, typed over the lifted underlying space, which
is where `schemeOpensEquiv` lives. -/
private noncomputable abbrev schemeULiftSheaf (X : Scheme.{u}) :
    TopCat.Sheaf CommRingCat.{u + 1} (TopCat.of (ULift.{u + 1} ↥X)) :=
  (schemeULift X).sheaf

set_option backward.isDefEq.respectTransparency false in
private instance (X : Scheme.{u}) : Functor.IsContinuous.{u + 1} (schemeOpensEquiv X).functor
    (Opens.grothendieckTopology (ULift.{u + 1} ↥X))
    (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
  schemeOpensEquiv_functor_isContinuous X

set_option backward.isDefEq.respectTransparency false in
private instance (X : Scheme.{u}) : Functor.IsContinuous.{u + 1} (schemeOpensEquiv X).inverse
    (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
    (Opens.grothendieckTopology (ULift.{u + 1} ↥X)) :=
  schemeOpensEquiv_inverse_isContinuous X

/-- The inverse of the structure-sheaf comparison of the universe lift. -/
private noncomputable def schemeULiftInvRingMap (X : Scheme.{u}) :
    ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 ⟶
      ((schemeOpensEquiv X).inverse.sheafPushforwardContinuous RingCat.{u + 1}
        (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
        (Opens.grothendieckTopology ↥(schemeULift X))).obj (schemeULift X).ringCatSheaf where
  hom :=
    { app := fun W => RingCat.ofHom ((schemeULiftRingTransport X).symm.iso W).toRingHom
      naturality := by
        intro W W' g
        ext r
        exact (schemeULiftRingTransport X).symm.naturality g r }

private lemma schemeULiftRingMap_counit (X : Scheme.{u}) :
    Functor.whiskerRight (NatTrans.op (schemeOpensEquiv X).toAdjunction.counit)
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj =
      (schemeULiftInvRingMap X).hom ≫
        (schemeOpensEquiv X).inverse.op.whiskerLeft (schemeULiftRingMap X).hom := by
  ext W r
  change _ = (schemeULiftRingTransport X).iso ((schemeOpensEquiv X).inverse.op.obj W)
    (((schemeULiftRingTransport X).symm.iso W) r)
  refine Eq.trans ?_ (((schemeULiftRingTransport X).iso _).apply_symm_apply _).symm
  exact congrArg (fun g => ((ringCatSheaf
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map g).hom r)
    (asSmallOpens_op_hom_eq _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma schemeULiftRingMap_unit (X : Scheme.{u}) :
    (schemeULiftRingMap X).hom ≫
        (schemeOpensEquiv X).functor.op.whiskerLeft (schemeULiftInvRingMap X).hom ≫
          Functor.whiskerRight (NatTrans.op (schemeOpensEquiv X).toAdjunction.unit)
            (schemeULift X).ringCatSheaf.obj =
      𝟙 (schemeULift X).ringCatSheaf.obj := by
  ext V r
  apply ((schemeULiftRingTransport X).iso V).injective
  change (schemeULiftRingTransport X).iso V
    (((schemeULift X).ringCatSheaf.obj.map ((schemeOpensEquiv X).toAdjunction.unit.app V.unop).op).hom
      (((schemeULiftRingTransport X).symm.iso ((schemeOpensEquiv X).functor.op.obj V))
        ((schemeULiftRingTransport X).iso V r))) = (schemeULiftRingTransport X).iso V r
  refine ((schemeULiftRingTransport X).naturality _ _).trans ?_
  refine (congrArg _ (((schemeULiftRingTransport X).iso _).apply_symm_apply _)).trans ?_
  change ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map _ ≫
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map _).hom
      ((schemeULiftRingTransport X).iso V r) = (schemeULiftRingTransport X).iso V r
  rw [← Functor.map_comp]
  refine (congrArg (fun g => ((ringCatSheaf
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map g).hom
      ((schemeULiftRingTransport X).iso V r)) (asSmallOpens_op_hom_eq _ (𝟙 _))).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward along the structure comparison, with every site over the lifted point set. -/
private noncomputable abbrev schemeULiftPush (X : Scheme.{u}) :=
  SheafOfModules.pushforward.{u + 1}
    (F := (schemeOpensEquiv X).functor)
    (J := Opens.grothendieckTopology (ULift.{u + 1} ↥X))
    (K := AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
    (S := ringCatSheaf (schemeULiftSheaf X))
    (R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
    (schemeULiftRingMap X)

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_schemeULiftPushMu (X : Scheme.{u})
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    IsIso (Functor.LaxMonoidal.μ (schemeULiftPush X) M N) :=
  TauCeti.SheafOfModules.isIso_pushforward_μ_of_adjunction
    (schemeOpensEquiv X).toAdjunction
    (S := schemeULiftSheaf X) (R := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
    (schemeULiftRingMap X) (schemeULiftInvRingMap X)
    (schemeULiftRingMap_counit X) (schemeULiftRingMap_unit X) M N

set_option backward.isDefEq.respectTransparency false in
/-- The module equivalence to the lifted scheme commutes with tensor products: the image of
a tensor product is the tensor product sheaf of the images. -/
noncomputable def schemeULiftModuleTensorIso (X : Scheme.{u})
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    (schemeULiftModuleEquiv X).functor.obj (M ⊗ N) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift X).sheaf).obj ((schemeULiftModuleEquiv X).functor.obj M)).obj
        ((schemeULiftModuleEquiv X).functor.obj N) := by
  haveI := isIso_schemeULiftPushMu X M N
  exact (asIso (Functor.LaxMonoidal.μ (schemeULiftPush X) M N)).symm ≪≫
    SheafOfModules.tensorUnderlyingIso (R := schemeULiftSheaf X) _ _ ≪≫
    (Stacks.SheafOfModules.Tensor.sheafTensorObjIso (schemeULift X).sheaf _ _).symm

/-- Two maps out of a tensor product sheaf agree when they agree on pure tensors. -/
private lemma sheafTensor_hom_ext_tmul {Y : Scheme.{u + 1}} {A B P : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)}
    (f g : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        Y.sheaf).obj A).obj B ⟶ P)
    (h : ∀ (U : (Opens ↥Y)ᵒᵖ) (x : A.val.obj U) (y : B.val.obj U),
      f.val.app U
          (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
            (Stacks.PresheafOfModules.tensorObj A.val B.val)).app U
            (x ⊗ₜ[Y.sheaf.obj.obj U] y)) =
        g.val.app U
          (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
            (Stacks.PresheafOfModules.tensorObj A.val B.val)).app U
            (x ⊗ₜ[Y.sheaf.obj.obj U] y))) :
    f = g := by
  apply ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).homEquiv
    (Stacks.PresheafOfModules.tensorObj A.val B.val) P).injective
  refine (Adjunction.homEquiv_unit _ _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U x y

/-- On pure tensors, the map of tensor product sheaves induced by two maps is the pure
tensor of the images. -/
private lemma sheafTensor_map_tmul {Y : Scheme.{u + 1}} {A A' B B' : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf Y.sheaf)}
    (f : A ⟶ A') (g : B ⟶ B') (U : (Opens ↥Y)ᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          Y.sheaf).map f).app B ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          Y.sheaf).obj A').map g).val.app U
        (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
          (Stacks.PresheafOfModules.tensorObj A.val B.val)).app U
          (x ⊗ₜ[Y.sheaf.obj.obj U] y)) =
      ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
          (Stacks.PresheafOfModules.tensorObj A'.val B'.val)).app U
          (f.val.app U x ⊗ₜ[Y.sheaf.obj.obj U] g.val.app U y) := by
  have e1 : (Stacks.SheafOfModules.Tensor.sheafification Y.sheaf).map
        (MonoidalCategory.tensorHom (C := PresheafOfModules (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
          f.val (𝟙 B.val)) ≫
      (Stacks.SheafOfModules.Tensor.sheafification Y.sheaf).map
        (MonoidalCategory.tensorHom (C := PresheafOfModules (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
          (𝟙 A'.val) g.val) =
      (Stacks.SheafOfModules.Tensor.sheafification Y.sheaf).map
        (MonoidalCategory.tensorHom (C := PresheafOfModules (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
          f.val g.val) := by
    refine ((Stacks.SheafOfModules.Tensor.sheafification Y.sheaf).map_comp _ _).symm.trans
      (congrArg _ ?_)
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (by rw [Category.comp_id, Category.id_comp]; rfl)
  refine (congrArg (fun z => z.val.app U
      (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
        (Stacks.PresheafOfModules.tensorObj A.val B.val)).app U
        (x ⊗ₜ[Y.sheaf.obj.obj U] y))) e1).trans ?_
  exact (Stacks.SheafOfModules.Tensor.unit_naturality_apply _ _ _).trans rfl

/-- The tensor map of the forgetful functor on a pure tensor of sections is the image of the
sheafification of that tensor. -/
private lemma forget_μ_tmul.{w} {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (P Q : SheafOfModules.{w} (ringCatSheaf R)) (U : Cᵒᵖ)
    (p : P.val.obj U) (q : Q.val.obj U) :
    (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) P Q).app U
        (p ⊗ₜ[R.obj.obj U] q) =
      (P.tensorUnderlyingIso Q).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (P.val ⊗ Q.val)).app U (p ⊗ₜ[R.obj.obj U] q)) :=
  (congrArg (fun φ => φ.app U (p ⊗ₜ[R.obj.obj U] q))
      (TauCeti.SheafOfModules.forget_μ R P Q)).trans
    (congrArg (fun φ => (P.tensorUnderlyingIso Q).inv.val.app U
        (φ.app U (p ⊗ₜ[R.obj.obj U] q)))
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app R (P.val ⊗ Q.val)))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `schemeULiftModuleTensorIso` sends a pure tensor to the pure tensor on the
lifted Zariski site. -/
private lemma schemeULiftModuleTensorIso_inv_tmul (X : Scheme.{u})
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (U : (Opens ↥(schemeULift X))ᵒᵖ)
    (a : ((schemeULiftModuleEquiv X).functor.obj M).val.obj U)
    (b : ((schemeULiftModuleEquiv X).functor.obj N).val.obj U) :
    (schemeULiftModuleTensorIso X M N).inv.val.app U
        (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction (schemeULift X).sheaf).unit.app
          (Stacks.PresheafOfModules.tensorObj ((schemeULiftModuleEquiv X).functor.obj M).val
            ((schemeULiftModuleEquiv X).functor.obj N).val)).app U
          (a ⊗ₜ[(schemeULift X).sheaf.obj.obj U] b)) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) M N).app
        ((schemeOpensEquiv X).functor.op.obj U) (by exact a ⊗ₜ b) := by
  have h1 := Stacks.PresheafOfModules.hom_congr_apply'
    (Stacks.SheafOfModules.Tensor.unit_comp_sheafificationIso_inv_app (schemeULift X).sheaf
      (Stacks.PresheafOfModules.tensorObj ((schemeULiftModuleEquiv X).functor.obj M).val
        ((schemeULiftModuleEquiv X).functor.obj N).val)) U
    (a ⊗ₜ[(schemeULift X).sheaf.obj.obj U] b)
  refine (congrArg (fun z => (Functor.LaxMonoidal.μ (schemeULiftPush X) M N).val.app U
    ((SheafOfModules.tensorUnderlyingIso (R := schemeULiftSheaf X)
      ((schemeULiftPush X).obj M) ((schemeULiftPush X).obj N)).inv.val.app U z)) h1).trans ?_
  have h2 : (SheafOfModules.tensorUnderlyingIso (R := schemeULiftSheaf X)
        ((schemeULiftPush X).obj M) ((schemeULiftPush X).obj N)).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf (schemeULiftSheaf X)).obj)).unit.app
            (((schemeULiftPush X).obj M).val ⊗ ((schemeULiftPush X).obj N).val)).app U
          (by exact a ⊗ₜ b)) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf (schemeULiftSheaf X)))
        ((schemeULiftPush X).obj M) ((schemeULiftPush X).obj N)).app U (by exact a ⊗ₜ b) := by
    exact (forget_μ_tmul (schemeULiftSheaf X)
      ((schemeULiftPush X).obj M) ((schemeULiftPush X).obj N) U a b).symm
  refine (congrArg (fun z => (Functor.LaxMonoidal.μ (schemeULiftPush X) M N).val.app U z)
    h2).trans ?_
  exact SheafOfModules.pushforward_μ_app_tmul (S := schemeULiftSheaf X)
    (R := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) (schemeULiftRingMap X) M N U a b

set_option backward.isDefEq.respectTransparency false in
/-- `schemeULiftModuleTensorIso` is natural in both modules. -/
theorem schemeULiftModuleTensorIso_naturality (X : Scheme.{u})
    {M M' N N' : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (schemeULiftModuleEquiv X).functor.map (f ⊗ₘ g) ≫
        (schemeULiftModuleTensorIso X M' N').hom =
      (schemeULiftModuleTensorIso X M N).hom ≫
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map ((schemeULiftModuleEquiv X).functor.map f)).app
          ((schemeULiftModuleEquiv X).functor.obj N) ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj ((schemeULiftModuleEquiv X).functor.obj M')).map
          ((schemeULiftModuleEquiv X).functor.map g)) := by
  have h : (schemeULiftModuleTensorIso X M N).inv ≫
        (schemeULiftModuleEquiv X).functor.map (f ⊗ₘ g) =
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map ((schemeULiftModuleEquiv X).functor.map f)).app
          ((schemeULiftModuleEquiv X).functor.obj N) ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj ((schemeULiftModuleEquiv X).functor.obj M')).map
          ((schemeULiftModuleEquiv X).functor.map g)) ≫
        (schemeULiftModuleTensorIso X M' N').inv := by
    refine sheafTensor_hom_ext_tmul _ _ fun U x y => ?_
    refine (congrArg (((schemeULiftModuleEquiv X).functor.map (f ⊗ₘ g)).val.app U)
      (schemeULiftModuleTensorIso_inv_tmul X M N U x y)).trans ?_
    refine Eq.trans ?_ ((congrArg ((schemeULiftModuleTensorIso X M' N').inv.val.app U)
      (sheafTensor_map_tmul ((schemeULiftModuleEquiv X).functor.map f)
        ((schemeULiftModuleEquiv X).functor.map g) U x y)).trans
      (schemeULiftModuleTensorIso_inv_tmul X M' N' U
        (((schemeULiftModuleEquiv X).functor.map f).val.app U x)
        (((schemeULiftModuleEquiv X).functor.map g).val.app U y))).symm
    exact Stacks.PresheafOfModules.hom_congr_apply'
      (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) f g).symm
      ((schemeOpensEquiv X).functor.op.obj U) (by exact x ⊗ₜ y)
  refine (Iso.hom_inv_id_assoc (schemeULiftModuleTensorIso X M N) _).symm.trans ?_
  refine congrArg (fun z => (schemeULiftModuleTensorIso X M N).hom ≫ z) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ (schemeULiftModuleTensorIso X M' N').hom) h).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (schemeULiftModuleTensorIso X M' N').inv_hom_id).trans (Category.comp_id _))

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
/-- Direct image tensor map on pure tensors of sections. -/
private lemma moduleDirectImage_μ_tmul {X S : Scheme.{u}} (f : X ⟶ S)
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (V : (AsSmall.{u + 1} S.Opens)ᵒᵖ) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    ∀ (m : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj V)
      (n : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj N).val.obj V),
    (Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) M N).val.app V
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) _ _).app V
          (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} S).1.obj.obj V] n)) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) M N).app
        (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
          (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)
        (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} X).1.obj.obj
          (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
            (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)] n) := by
  letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  intro m n
  have h := HodgeAtoms.Stack.moduleDirectImageLaxMonoidalMu_pureTensor
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    (𝟙 ((CategoryTheory.Sheaf.moduleDirectImage
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M))
    (𝟙 ((CategoryTheory.Sheaf.moduleDirectImage
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj N)) V m n
  dsimp only at h
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] at h
  refine (congrArg (fun z => (Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) M N).val.app V z)
    (forget_μ_tmul _ _ _ V m n)).trans (h.trans ?_)
  change CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalMuBilinearFun
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f) M N V m n = _
  refine (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalMuBilinearFun_eq _ M N V m n).trans ?_
  let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let J := eS.inverse.inducedTopology (Opens.grothendieckTopology S)
  let K := eX.inverse.inducedTopology (Opens.grothendieckTopology X)
  let : Limits.PreservesLimitsOfSize.{0, 0}
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R :=
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R := inferInstance
  let : BraidedCategory (Sheaf J (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : BraidedCategory (Sheaf K (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hpair : ∀ (A B : CategoryTheory.Sheaf
        ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology X)) (Type (u + 1)))
      (W : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (x : A.obj.obj (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj W))
      (y : B.obj.obj (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj W)),
      (CategoryTheory.Functor.LaxMonoidal.μ
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R A B).hom.app W (x, y) =
        (x, y)  := by
    intro A B W x y
    let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let JS := Opens.grothendieckTopology S
    let JX := Opens.grothendieckTopology X
    let J := eS.inverse.inducedTopology JS
    let K := eX.inverse.inducedTopology JX
    let G := Opens.map f.base ⋙ eX.functor
    have : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
    let F := eS.inverse ⋙ G
    have : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
    let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
    let : BraidedCategory (Sheaf J (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (Sheaf K (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : R.Braided := Functor.Braided.ofChosenFiniteProducts R
    have h1 : CategoryTheory.Functor.LaxMonoidal.μ R A B ≫
        R.map (CartesianMonoidalCategory.fst A B) =
        CartesianMonoidalCategory.fst (R.obj A) (R.obj B) := by simp
    have h2 : CategoryTheory.Functor.LaxMonoidal.μ R A B ≫
        R.map (CartesianMonoidalCategory.snd A B) =
        CartesianMonoidalCategory.snd (R.obj A) (R.obj B) := by simp
    have hfst := ConcreteCategory.congr_hom (CC := fun A => A)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) W) (x, y)
    have hsnd := ConcreteCategory.congr_hom (CC := fun A => A)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h2) W) (x, y)
    exact Prod.ext hfst hsnd
  refine (congrArg (fun z => (CategoryTheory.Sheaf.moduleTensorBilinearSheafMap
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 M N).hom.app
      (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
        (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V) z)
    (hpair _ _ V m n)).trans ?_
  exact (CategoryTheory.Sheaf.moduleTensorBilinearSheafMap_app_tmul _ M N _ m n).trans
    (forget_μ_tmul _ M N _ m n).symm

section Square

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {Lφ : A ⥤ C} {Rφ : C ⥤ A} {Lg : B ⥤ D} {Rg : D ⥤ B} (adjφ : Lφ ⊣ Rφ) (adjg : Lg ⊣ Rg)
  (eS : A ⥤ B) (eX : C ⥤ D) (sq : Rφ ⋙ eS ⟶ eX ⋙ Rg)

/-- The comparison of left adjoints induced by a comparison `sq` of right adjoints. -/
private def squareHom (M : A) : Lg.obj (eS.obj M) ⟶ eX.obj (Lφ.obj M) :=
  (adjg.homEquiv _ _).symm (eS.map (adjφ.unit.app M) ≫ sq.app (Lφ.obj M))

private lemma homEquiv_squareHom (M : A) :
    adjg.homEquiv _ _ (squareHom adjφ adjg eS eX sq M) =
      eS.map (adjφ.unit.app M) ≫ sq.app (Lφ.obj M) :=
  Equiv.apply_symm_apply _ _

private lemma homEquiv_squareHom_comp (M : A) (W : C) (h : Lφ.obj M ⟶ W) :
    adjg.homEquiv _ _ (squareHom adjφ adjg eS eX sq M ≫ eX.map h) =
      eS.map (adjφ.homEquiv M W h) ≫ sq.app W := by
  rw [Adjunction.homEquiv_naturality_right, squareHom, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun z => eS.map (adjφ.unit.app M) ≫ z) (sq.naturality h).symm

private lemma squareHom_naturality {M M' : A} (φ : M ⟶ M') :
    Lg.map (eS.map φ) ≫ squareHom adjφ adjg eS eX sq M' =
      squareHom adjφ adjg eS eX sq M ≫ eX.map (Lφ.map φ) := by
  apply (adjg.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_squareHom_comp, squareHom,
    Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp, Adjunction.homEquiv_unit]
  exact congrArg (fun z => eS.map z ≫ sq.app (Lφ.obj M')) (adjφ.unit.naturality φ)

private lemma isIso_squareHom [eS.Full] [eS.Faithful] [eX.Full] [eX.Faithful] [eX.EssSurj]
    [IsIso sq] (M : A) : IsIso (squareHom adjφ adjg eS eX sq M) := by
  have hinj : ∀ (W : C) (h₁ h₂ : Lφ.obj M ⟶ W),
      squareHom adjφ adjg eS eX sq M ≫ eX.map h₁ =
        squareHom adjφ adjg eS eX sq M ≫ eX.map h₂ → h₁ = h₂ := by
    intro W h₁ h₂ hh
    have := congrArg (adjg.homEquiv _ _) hh
    rw [homEquiv_squareHom_comp, homEquiv_squareHom_comp, cancel_mono] at this
    exact (adjφ.homEquiv _ _).injective (eS.map_injective this)
  let T := Lg.obj (eS.obj M)
  let ε := eX.objObjPreimageIso T
  let h := (adjφ.homEquiv M (eX.objPreimage T)).symm
    (eS.preimage (adjg.homEquiv _ _ ε.inv ≫ inv (sq.app (eX.objPreimage T))))
  have h1 : squareHom adjφ adjg eS eX sq M ≫ eX.map h = ε.inv := by
    apply (adjg.homEquiv _ _).injective
    rw [homEquiv_squareHom_comp, Equiv.apply_symm_apply, Functor.map_preimage,
      Category.assoc, IsIso.inv_hom_id]
    exact Category.comp_id _
  refine ⟨eX.map h ≫ ε.hom, ?_, ?_⟩
  · rw [← Category.assoc, h1, Iso.inv_hom_id]
  · obtain ⟨k, hk⟩ := eX.map_surjective (ε.hom ≫ squareHom adjφ adjg eS eX sq M)
    have h2 : h ≫ k = 𝟙 _ := hinj _ _ _ (by
      rw [eX.map_comp, eX.map_id, hk, Category.comp_id, ← Category.assoc, h1, Iso.inv_hom_id_assoc])
    rw [Category.assoc, ← hk, ← eX.map_comp, h2, eX.map_id]

end Square

section SquareTensor

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  [MonoidalCategory A] [MonoidalCategory C]
  {Lφ : A ⥤ C} {Rφ : C ⥤ A} [Rφ.LaxMonoidal] {Lg : B ⥤ D} {Rg : D ⥤ B}
  (adjφ : Lφ ⊣ Rφ) (adjg : Lg ⊣ Rg) (eS : A ⥤ B) (eX : C ⥤ D) (sq : Rφ ⋙ eS ⟶ eX ⋙ Rg)

/-- The comparison of left adjoints intertwines the oplax tensor map of `Lφ` with a given
composite, when the corresponding identity holds between the transposed maps. -/
private lemma squareHom_tensor [Lφ.OplaxMonoidal] [adjφ.IsMonoidal]
    (M N : A) {t : B} (a : t ⟶ eS.obj (M ⊗ N)) {T₀ T : D}
    (c : Lg.obj t ⟶ T₀) (m : T₀ ⟶ T) (b : T ⟶ eX.obj (Lφ.obj M ⊗ Lφ.obj N))
    (h : a ≫ eS.map ((adjφ.unit.app M ⊗ₘ adjφ.unit.app N) ≫
          Functor.LaxMonoidal.μ Rφ (Lφ.obj M) (Lφ.obj N)) ≫ sq.app _ =
      adjg.unit.app t ≫ Rg.map (c ≫ m ≫ b)) :
    Lg.map a ≫ squareHom adjφ adjg eS eX sq (M ⊗ N) ≫
        eX.map (Functor.OplaxMonoidal.δ Lφ M N) = c ≫ m ≫ b := by
  apply (adjg.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_squareHom_comp, Adjunction.homEquiv_unit,
    Adjunction.unit_app_tensor_comp_map_δ, Adjunction.homEquiv_unit]
  exact h

end SquareTensor

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison of modules at one object: the adjoint transpose of the unit of
the lifted Zariski adjunction, read through the pushforward comparison. -/
private noncomputable def schemeULiftPullbackHom {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom).obj
        ((schemeULiftModuleEquiv S).functor.obj M) ⟶
      (schemeULiftModuleEquiv X).functor.obj
        ((CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M) :=
  squareHom
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (schemeULiftMap f).toLRSHom.toShHom)
    (schemeULiftModuleEquiv S).functor (schemeULiftModuleEquiv X).functor
    (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv M

attribute [local irreducible] schemeULiftModuleEquiv schemeULiftModuleEquiv_comp_modulePushforward_iso
  zariskiLiftedRingedToposMorphism CategoryTheory.Sheaf.modulePullback
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction CategoryTheory.Sheaf.moduleDirectImage in
set_option backward.isDefEq.respectTransparency false in
private lemma homEquiv_schemeULiftPullbackHom {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        (schemeULiftMap f).toLRSHom.toShHom).homEquiv _ _ (schemeULiftPullbackHom f M) =
      (schemeULiftModuleEquiv S).functor.map ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M) ≫
        (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
          ((CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M) := by
  delta schemeULiftPullbackHom
  exact homEquiv_squareHom
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (schemeULiftMap f).toLRSHom.toShHom)
    (schemeULiftModuleEquiv S).functor (schemeULiftModuleEquiv X).functor
    (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv M

/-- The module equivalence to the lifted scheme on sections of a map. -/
private lemma schemeULiftModuleEquiv_map_apply (X : Scheme.{u})
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
    (k : A ⟶ B) (U : (Opens ↥(schemeULift X))ᵒᵖ)
    (x : ((schemeULiftModuleEquiv X).functor.obj A).val.obj U) :
    (((schemeULiftModuleEquiv X).functor.map k).val.app U x :
        B.val.obj ((schemeOpensEquiv X).functor.op.obj U)) =
      k.val.app ((schemeOpensEquiv X).functor.op.obj U) x :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Module pullback along the lifted morphism of schemes agrees, under the equivalences to
the lifted schemes, with module pullback on the lifted Zariski sites. -/
noncomputable def schemeULiftPullbackIso {X S : Scheme.{u}} (f : X ⟶ S) :
    (schemeULiftModuleEquiv S).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom ≅
      CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f) ⋙
        (schemeULiftModuleEquiv X).functor :=
  haveI : ∀ M, IsIso (schemeULiftPullbackHom f M) := fun M => by
    unfold schemeULiftPullbackHom
    exact isIso_squareHom _ _ _ _ _ M
  NatIso.ofComponents (fun M => asIso (schemeULiftPullbackHom f M)) (fun φ => by
    exact squareHom_naturality _ _ _ _ _ φ)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse pushforward comparison is restriction along the equality of the two
preimages of an open. -/
private lemma pushforwardIso_inv_app_apply {X S : Scheme.{u}} (f : X ⟶ S)
    (W : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (U : (Opens ↥(schemeULift S))ᵒᵖ)
    (t : W.val.obj (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
      Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj U.unop)))) :
    (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app W).val.app U t :
        W.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj
          ((Opens.map (schemeULiftMap f).base).obj U.unop)))) =
      W.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm)) t :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The direct image side of the pullback tensor compatibility on a pure tensor. -/
private lemma schemeULiftPullback_tensor_left {X S : Scheme.{u}} (f : X ⟶ S)
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))
    (P Q : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (uM : M ⟶ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj P)
    (uN : N ⟶ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj Q)
    (U : (Opens ↥(schemeULift S))ᵒᵖ)
    (x : ((schemeULiftModuleEquiv S).functor.obj M).val.obj U)
    (y : ((schemeULiftModuleEquiv S).functor.obj N).val.obj U) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app (P ⊗ Q)).val.app U)
        ((Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) P Q).val.app ((schemeOpensEquiv S).functor.op.obj U)
          ((uM ⊗ₘ uN).val.app ((schemeOpensEquiv S).functor.op.obj U)
            ((schemeULiftModuleTensorIso S M N).inv.val.app U
              (((Stacks.SheafOfModules.Tensor.sheafificationAdjunction
                  (schemeULift S).sheaf).unit.app
                (Stacks.PresheafOfModules.tensorObj ((schemeULiftModuleEquiv S).functor.obj M).val
                  ((schemeULiftModuleEquiv S).functor.obj N).val)).app U
                (x ⊗ₜ[(schemeULift S).sheaf.obj.obj U] y))))) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) P Q).app
        ((schemeOpensEquiv X).functor.op.obj ((Opens.map (schemeULiftMap f).base).op.obj U))
        (by exact
          P.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm))
              (uM.val.app ((schemeOpensEquiv S).functor.op.obj U) x) ⊗ₜ
            Q.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm))
              (uN.val.app ((schemeOpensEquiv S).functor.op.obj U) y)) := by
  letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let FS := (schemeOpensEquiv S).functor.op.obj U
  let ux := uM.val.app FS x
  let uy := uN.val.app FS y
  let h := eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm)
  have h2 := Stacks.PresheafOfModules.hom_congr_apply'
    (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) uM uN).symm FS
    (by exact x ⊗ₜ y)
  refine (congrArg (fun z => (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
      (P ⊗ Q)).val.app U) ((Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) P Q).val.app FS
        ((uM ⊗ₘ uN).val.app FS z)))
    (schemeULiftModuleTensorIso_inv_tmul S M N U x y)).trans ?_
  refine (congrArg (fun z => (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
      (P ⊗ Q)).val.app U) ((Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) P Q).val.app FS z)) h2).trans ?_
  refine (congrArg (fun z => (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
      (P ⊗ Q)).val.app U) z) (moduleDirectImage_μ_tmul f P Q FS ux uy)).trans ?_
  refine (pushforwardIso_inv_app_apply f (P ⊗ Q) U _).trans ?_
  exact (PresheafOfModules.naturality_apply (Functor.LaxMonoidal.μ (SheafOfModules.forget
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) P Q) h _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison on the image of a section under the unit. -/
private lemma schemeULiftPullbackHom_unit_apply {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))
    (U : (Opens ↥(schemeULift S))ᵒᵖ)
    (x : ((schemeULiftModuleEquiv S).functor.obj M).val.obj U) :
    (schemeULiftPullbackHom f M).val.app ((Opens.map (schemeULiftMap f).base).op.obj U)
        (((Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          (schemeULiftMap f).toLRSHom.toShHom).unit.app
            ((schemeULiftModuleEquiv S).functor.obj M)).val.app U x) =
      ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.map
        (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm))
        (((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M).val.app ((schemeOpensEquiv S).functor.op.obj U) x) := by
  have e2 := (Adjunction.homEquiv_unit
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (schemeULiftMap f).toLRSHom.toShHom) _ _ _).symm.trans
    (homEquiv_schemeULiftPullbackHom f M)
  refine (congrArg (fun k : (schemeULiftModuleEquiv S).functor.obj M ⟶
      (Stacks.RingedSpaceModuleAdjunction.modulePushforward
        (schemeULiftMap f).toLRSHom.toShHom).obj
        ((schemeULiftModuleEquiv X).functor.obj ((CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M)) => k.val.app U x) e2).trans ?_
  refine (congrArg (fun z => ((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app
      ((CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M)).val.app U z)
    (schemeULiftModuleEquiv_map_apply S ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M) U x)).trans ?_
  exact pushforwardIso_inv_app_apply f _ U _

set_option backward.isDefEq.respectTransparency false in
private lemma schemeULiftPullbackHom_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    schemeULiftPullbackHom f M =
      squareHom
        (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
        (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          (schemeULiftMap f).toLRSHom.toShHom)
        (schemeULiftModuleEquiv S).functor (schemeULiftModuleEquiv X).functor
        (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv M := by
  delta schemeULiftPullbackHom
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma schemeULiftPullbackIso_hom_app {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    (schemeULiftPullbackIso f).hom.app M = schemeULiftPullbackHom f M :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The section identity behind the pullback tensor compatibility. -/
private lemma schemeULiftPullback_tensor_section {X S : Scheme.{u}} (f : X ⟶ S)
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))
    (P Q : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (uM : M ⟶ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj P)
    (uN : N ⟶ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj Q)
    (hM : (Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom).obj ((schemeULiftModuleEquiv S).functor.obj M) ⟶
      (schemeULiftModuleEquiv X).functor.obj P)
    (hN : (Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom).obj ((schemeULiftModuleEquiv S).functor.obj N) ⟶
      (schemeULiftModuleEquiv X).functor.obj Q)
    (hhM : ∀ (U : (Opens ↥(schemeULift S))ᵒᵖ)
        (x : ((schemeULiftModuleEquiv S).functor.obj M).val.obj U),
      hM.val.app ((Opens.map (schemeULiftMap f).base).op.obj U)
          (((Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          (schemeULiftMap f).toLRSHom.toShHom).unit.app
              ((schemeULiftModuleEquiv S).functor.obj M)).val.app U x) =
        P.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm))
          (uM.val.app ((schemeOpensEquiv S).functor.op.obj U) x))
    (hhN : ∀ (U : (Opens ↥(schemeULift S))ᵒᵖ)
        (x : ((schemeULiftModuleEquiv S).functor.obj N).val.obj U),
      hN.val.app ((Opens.map (schemeULiftMap f).base).op.obj U)
          (((Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          (schemeULiftMap f).toLRSHom.toShHom).unit.app
              ((schemeULiftModuleEquiv S).functor.obj N)).val.app U x) =
        Q.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U.unop).symm))
          (uN.val.app ((schemeOpensEquiv S).functor.op.obj U) x)) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    (schemeULiftModuleTensorIso S M N).inv ≫
        (schemeULiftModuleEquiv S).functor.map
          ((uM ⊗ₘ uN) ≫ Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) P Q) ≫
        (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app (P ⊗ Q) =
      (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
          (schemeULiftMap f).toLRSHom.toShHom).unit.app _ ≫
        (Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).map
          ((Stacks.RingedSpace.comparisonNatTrans (schemeULiftMap f).toLRSHom.toShHom).app
        ((schemeULiftModuleEquiv S).functor.obj M, (schemeULiftModuleEquiv S).functor.obj N) ≫
              (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map hM).app _ ≫
          ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj _).map hN) ≫
            (schemeULiftModuleTensorIso X P Q).inv) := by
  refine sheafTensor_hom_ext_tmul _ _ fun U x y => ?_
  refine (schemeULiftPullback_tensor_left f M N P Q uM uN U x y).trans (Eq.symm ?_)
  refine (congrArg (fun z => (schemeULiftModuleTensorIso X P Q).inv.val.app
      ((Opens.map (schemeULiftMap f).base).op.obj U)
      (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map hM).app _ ≫
          ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj _).map hN)).val.app ((Opens.map (schemeULiftMap f).base).op.obj U) z))
    (Stacks.RingedSpace.comparisonNatTrans_homEquiv_unit_tmul
      (schemeULiftMap f).toLRSHom.toShHom ((schemeULiftModuleEquiv S).functor.obj M)
      ((schemeULiftModuleEquiv S).functor.obj N) U x y)).trans ?_
  refine (congrArg (fun z => (schemeULiftModuleTensorIso X P Q).inv.val.app
      ((Opens.map (schemeULiftMap f).base).op.obj U) z)
    (sheafTensor_map_tmul hM hN ((Opens.map (schemeULiftMap f).base).op.obj U) _ _)).trans ?_
  refine (schemeULiftModuleTensorIso_inv_tmul X P Q
    ((Opens.map (schemeULiftMap f).base).op.obj U) _ _).trans ?_
  refine congrArg₂ (fun a b => (Functor.LaxMonoidal.μ (SheafOfModules.forget
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) P Q).app
    ((schemeOpensEquiv X).functor.op.obj ((Opens.map (schemeULiftMap f).base).op.obj U))
    (by exact a ⊗ₜ b)) ?_ ?_
  · exact hhM U x
  · exact hhN U y

set_option backward.isDefEq.respectTransparency false in
/-- The module pullback comparison intertwines the two pullback tensor maps. -/
theorem schemeULiftPullbackIso_tensor {X S : Scheme.{u}} (f : X ⟶ S)
    (M N : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    letI := (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).leftAdjointOplaxMonoidal
    (Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom).map
        (schemeULiftModuleTensorIso S M N).inv ≫
      (schemeULiftPullbackIso f).hom.app (M ⊗ N) ≫
        (schemeULiftModuleEquiv X).functor.map
          (Functor.OplaxMonoidal.δ (CategoryTheory.Sheaf.modulePullback.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) M N) =
    (Stacks.RingedSpace.comparisonNatTrans (schemeULiftMap f).toLRSHom.toShHom).app
        ((schemeULiftModuleEquiv S).functor.obj M,
          (schemeULiftModuleEquiv S).functor.obj N) ≫
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map ((schemeULiftPullbackIso f).hom.app M)).app _ ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj _).map ((schemeULiftPullbackIso f).hom.app N)) ≫
      (schemeULiftModuleTensorIso X _ _).inv := by
  letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  have hsec := schemeULiftPullback_tensor_section f M N
    ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M) ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj N)
    ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app M) ((CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).unit.app N)
    (schemeULiftPullbackHom f M) (schemeULiftPullbackHom f N)
    (schemeULiftPullbackHom_unit_apply f M) (schemeULiftPullbackHom_unit_apply f N)
  letI := (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).leftAdjointOplaxMonoidal
  have h := squareHom_tensor (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (schemeULiftMap f).toLRSHom.toShHom)
    (schemeULiftModuleEquiv S).functor (schemeULiftModuleEquiv X).functor
    (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv M N
    (schemeULiftModuleTensorIso S M N).inv _ _ _ hsec
  rw [schemeULiftPullbackIso_hom_app, schemeULiftPullbackIso_hom_app,
    schemeULiftPullbackIso_hom_app, schemeULiftPullbackHom_eq f (M ⊗ N)]
  exact h

end HodgeAtoms.SchemeEtaleZariski
