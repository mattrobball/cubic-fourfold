module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.normal_native_action_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom

public noncomputable section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Flattening the native scalar action gives the scaled Picard arrow with the
scalar of the source identified by the restriction along the projected arrow. -/
theorem normalNativeScaledMap {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    {a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck} (f : a ⟶ b) :
    let k := (totalStackComparison P).map ((map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd R X) (totalStackProj P))).map f)
    ∃ h : a.fiber.fst.1.as = R.map k.base.base.op b.fiber.fst.1.as,
      (totalStackComparison P).map ((map (nativeScalarAction L)).map f) =
        normalPicardScaledArrowFrom L k b.fiber.fst.1.as a.fiber.fst.1.as h := by
  intro k
  have h : a.fiber.fst.1.as = R.map k.base.base.op b.fiber.fst.1.as :=
    Discrete.eq_of_hom (scalarDomainComparison.map f).fiber.1
  refine ⟨h, ?_⟩
  rw [normalNativeActionMap, normalPicardScaledArrowFrom_eq]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  exact Category.assoc ((L.scalar (scalarDomainComparison.obj a).base a.fiber.fst.1.as).map k.fiber)
    (eqToHom (congrArg (fun r => (L.scalar (scalarDomainComparison.obj a).base r).obj
      ((P.map k.base.op.toLoc).toFunctor.obj (scalarDomainComparison.obj b).fiber.2)) h))
    ((L.scalarRestriction k.base b.fiber.fst.1.as).inv.app (scalarDomainComparison.obj b).fiber.2)

end HodgeAtoms.Stack
