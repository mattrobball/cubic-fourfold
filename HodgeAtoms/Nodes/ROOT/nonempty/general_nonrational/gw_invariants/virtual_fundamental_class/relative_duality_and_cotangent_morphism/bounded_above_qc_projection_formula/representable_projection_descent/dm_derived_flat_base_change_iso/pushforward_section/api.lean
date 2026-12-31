module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open TopologicalSpace Opposite

theorem schemeULiftPushforward_inv_heq {X S : Scheme.{u}} (f : X ⟶ S)
    (W : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (U : (Opens ↥(schemeULift S))ᵒᵖ)
    (t : ((schemeULiftModuleEquiv S).functor.obj
      ((CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj W)).val.obj U) :
    HEq (((schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv.app W).val.app U t) t := by
  have he : op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
      Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj U.unop)) =
      op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj U.unop)) := by
    apply congrArg op
    apply ULift.down_injective (α := X.Opens)
    apply Opens.ext
    ext x
    change (f.base x ∈ ULift.down '' U.unop.carrier) ↔
      x ∈ ULift.down '' (ULift.map f.base ⁻¹' U.unop.carrier)
    constructor
    · rintro ⟨⟨y⟩, hy, h⟩
      refine ⟨ULift.up x, ?_, rfl⟩
      change ULift.up (f.base x) ∈ U.unop.carrier
      exact (congrArg ULift.up h) ▸ hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ULift.map f.base y, hy, rfl⟩
  have h {A B : (AsSmall.{u + 1} X.Opens)ᵒᵖ} (e : A = B) (x : W.val.obj A) :
      HEq (W.val.map (eqToHom e) x) x := by
    subst B
    exact heq_of_eq (Stacks.PresheafOfModules.map_id_apply _ _ _)
  exact h he t

end HodgeAtoms.SchemeEtaleZariski
