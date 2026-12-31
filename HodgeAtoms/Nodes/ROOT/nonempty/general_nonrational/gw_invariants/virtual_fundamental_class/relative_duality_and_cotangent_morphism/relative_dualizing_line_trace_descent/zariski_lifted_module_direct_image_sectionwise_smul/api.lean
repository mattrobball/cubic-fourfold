module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
import all Mathlib.CategoryTheory.Monoidal.Grp
import all Mathlib.CategoryTheory.Monoidal.Mon
import all Mathlib.CategoryTheory.Sites.Continuous
import all Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import all Mathlib.CategoryTheory.Functor.FullyFaithful
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import all Mathlib.Algebra.Category.ModuleCat.Presheaf
import all Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageObject
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageScalarLaws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageSectionModule
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageObject
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageScalarLaws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageSectionModule

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Read on the native section type, the scalar action of the lifted ringed-topos
direct image of the lifted sheaf is the universe lift of the native action of the
structure-sheaf map of `f`. -/
@[blueprint "zariski_lifted_module_direct_image_sectionwise_smul_aux"]
theorem zariskiLiftedModuleDirectImage_sectionwise_smul_aux {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)
      (x : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U),
      (((r • x : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U) :
        ULift.{u+1} ((M.val.obj (Opposite.op
          ((Opens.map f.base).obj (AsSmall.down.obj U.unop))) : Type u))) =
        ULift.up
          (((M.val.obj (Opposite.op
              ((Opens.map f.base).obj (AsSmall.down.obj U.unop)))).smul
            ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom
              ((r : ULift.{u+1} ((S.ringCatSheaf.obj.obj (Opposite.op
                (AsSmall.down.obj U.unop))) : Type u))).down)).asHom
            ((x : ULift.{u+1} ((M.val.obj (Opposite.op
              ((Opens.map f.base).obj (AsSmall.down.obj U.unop))) : Type u))).down))) := by
  intro M U r x
  let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
  let M' := (nativeZariskiSheafLift X).obj M
  let eS : S.Opens ≌ AsSmall.{u+1} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
  let JS := Opens.grothendieckTopology S
  let JX := Opens.grothendieckTopology X
  let J := eS.inverse.inducedTopology JS
  let K := eX.inverse.inducedTopology JX
  let G := Opens.map f.base ⋙ eX.functor
  letI : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
  let F := eS.inverse ⋙ G
  letI : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
  let RS := (zariskiLiftedCommRingSheaf.{u,u+1} S).1
  let RX := (zariskiLiftedCommRingSheaf.{u,u+1} X).1
  let a := (sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map
      (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv RS RX)
        φ.structureMap)
  let XM := (SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
      sheafCompose K (forget AddCommGrpCat.{u+1})).obj M'
  let SR := (sheafCompose K (forget CommRingCat.{u+1})).obj RX
  letI : @BraidedCategory (Sheaf J (Type (u+1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u+1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Limits.PreservesLimitsOfSize.{0,0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  letI : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let hF := @Functor.Monoidal.ofChosenFiniteProducts
    _ _ _ _ _ _ φ.geometric.R inferInstance
  letI : φ.geometric.R.Monoidal := hF
  let act : φ.geometric.R.obj SR ⊗ φ.geometric.R.obj XM ⟶ φ.geometric.R.obj XM :=
    Functor.LaxMonoidal.μ φ.geometric.R SR XM ≫
      φ.geometric.R.map (moduleSheafScalarAction RX M')
  -- Step 1: the smul on the direct image at `U` is the internal action on the
  -- ring-mapped scalar (restriction of scalars along `a`).
  have h1 : (r • x : ((moduleDirectImage φ).obj M').val.obj U)
      = act.hom.app U ((a.hom.app U).hom r, x) := rfl
  -- Step 2: the ring map of the lifted ringed-topos morphism at `U`.
  have h2 : (a.hom.app U).hom r
      = ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down) :=
    zariskiLiftedModuleDirectImageRingMap_app f U r
  apply ULift.ext
  rw [h1, h2]
  -- Step 3: the product comparison of the right adjoint is the identity on pairs.
  have hμfst : ∀ (s : (φ.geometric.R.obj SR).obj.obj U) (y : (φ.geometric.R.obj XM).obj.obj U),
      ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U (s, y)).1 = s := by
    intro s y
    have h := congrArg (fun g => g.hom.app U (s, y))
      (Functor.Monoidal.μ_fst (F := φ.geometric.R) SR XM)
    change (((F.sheafPushforwardContinuous (Type (u+1)) J K).map
      (CartesianMonoidalCategory.fst SR XM)).hom.app U
        ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U (s, y))) = s at h
    have hmapFst := Functor.sheafPushforwardContinuous_map_hom_app F (Type (u+1)) J K
      (CartesianMonoidalCategory.fst SR XM) U
    rw [hmapFst] at h
    exact h
  have hμsnd : ∀ (s : (φ.geometric.R.obj SR).obj.obj U) (y : (φ.geometric.R.obj XM).obj.obj U),
      ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U (s, y)).2 = y := by
    intro s y
    have h := congrArg (fun g => g.hom.app U (s, y))
      (Functor.Monoidal.μ_snd (F := φ.geometric.R) SR XM)
    change (((F.sheafPushforwardContinuous (Type (u+1)) J K).map
      (CartesianMonoidalCategory.snd SR XM)).hom.app U
        ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U (s, y))) = y at h
    have hmapSnd := Functor.sheafPushforwardContinuous_map_hom_app F (Type (u+1)) J K
      (CartesianMonoidalCategory.snd SR XM) U
    rw [hmapSnd] at h
    exact h
  have hμ : ∀ (s : (φ.geometric.R.obj SR).obj.obj U) (y : (φ.geometric.R.obj XM).obj.obj U),
      ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U (s, y)) = (s, y) :=
    fun s y => Prod.ext (hμfst s y) (hμsnd s y)
  -- Step 4: the pushed-forward internal action evaluates at the underlying open.
  show ((φ.geometric.R.map (moduleSheafScalarAction RX M')).hom.app U
    ((Functor.LaxMonoidal.μ φ.geometric.R SR XM).hom.app U
      (ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down),
        x))).down =
    ((M.val.obj (Opposite.op
        ((Opens.map f.base).obj (AsSmall.down.obj U.unop)))).smul
      ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down)).asHom
      ((x : ULift.{u+1} ((M.val.obj (Opposite.op
        ((Opens.map f.base).obj (AsSmall.down.obj U.unop))) : Type u))).down)
  rw [hμ (ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down)) x]
  change ((moduleSheafScalarAction RX M').hom.app
    (Opposite.op (F.obj (Opposite.unop U)))
    (ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down), x)).down = _
  rfl

end HodgeAtoms.SchemeEtaleZariski
