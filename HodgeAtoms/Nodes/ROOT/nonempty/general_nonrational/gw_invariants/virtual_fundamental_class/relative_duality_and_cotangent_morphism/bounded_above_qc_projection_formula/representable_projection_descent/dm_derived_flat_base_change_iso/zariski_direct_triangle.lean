module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.thin_sections

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism f

theorem zariskiDirectTriangle_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (z : RingedToposMorphism.Iso Z[a ≫ b] (RingedToposMorphism.comp Z[b] Z[a]))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} A).1))
    (U : (AsSmall.{u + 1} C.Opens)ᵒᵖ) (x : ((moduleDirectImage Z[a ≫ b]).obj P).val.obj U) :
    ((moduleDirectImageTwoIso z).inv.app P ≫
      (moduleDirectImageCompIso Z[b] Z[a]).inv.app P).val.app U x = x := by
  let J := (AsSmall.equiv : A.Opens ≌ AsSmall.{u + 1} A.Opens).inverse.inducedTopology
    (Opens.grothendieckTopology A)
  let W : AsSmall.{u + 1} A.Opens :=
    (AsSmall.equiv : A.Opens ≌ AsSmall.{u + 1} A.Opens).functor.obj
      ((Opens.map (a ≫ b).base).obj (AsSmall.down.obj U.unop))
  letI : J.Subcanonical := HodgeAtoms.Stack.asSmallOpens_subcanonical A
  letI : Subsingleton (W ⟶ W) := ⟨fun f g => ULift.down_injective (Subsingleton.elim _ _)⟩
  let e : ∀ X : Sheaf J (Type (u + 1)), X.obj.obj (op W) → X.obj.obj (op W) :=
    fun X t => (z.toGeometricIso.beta.hom.app X).hom.app U t
  have he {X Y : Sheaf J (Type (u + 1))} (f : X ⟶ Y) (x : X.obj.obj (op W)) :
      e Y (f.hom.app (op W) x) = f.hom.app (op W) (e X x) :=
    congrArg (fun k => k.hom.app U x) (z.toGeometricIso.beta.hom.naturality f)
  let X := (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} A).1) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})).obj P
  have hd := moduleDirectImageTwoIso_inv_app_underlying z P
  have hc := moduleDirectImageCompIso_inv_app_underlying Z[b] Z[a] P
  exact (congrArg (fun k => k.hom.app U (((moduleDirectImageTwoIso z).inv.app P).val.app U x)) hc).trans
    ((congrArg (fun k => k.hom.app U x) hd).trans (thinSections_endomorphism W e he X x))

end HodgeAtoms.SchemeEtaleZariski
