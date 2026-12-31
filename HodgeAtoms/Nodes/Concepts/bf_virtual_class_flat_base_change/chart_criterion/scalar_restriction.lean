module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chosen_scalar

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A scalar on the flat slice whose chosen realization is the restriction of
a function is the restriction of the corresponding lifted scalar. -/
theorem flatSlice_scalar_eq_of_value
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (Y : AsSmall.{1} F.CoGrothendieck) :
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let real := flatSlice_vectorModuleRealization F site Y
    ∀ {B A : Over Y} (f : B ⟶ A) (t : Scheme.Γ.obj (op (down.obj A.left).base.left))
      (hΓ : T.obj.obj (op A.left) =
        CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op (down.obj A.left).base.left))))
      (s : (ringCatSheaf (T.over Y)).obj.obj (op B))
      (_ : (real.choose.hom.app (op B) s).down = (down.map f.left).base.left.appTop t),
      s = (ringCatSheaf T).obj.map f.left.op
        (show (ringCatSheaf T).obj.obj (op A.left) from
          (eqToHom hΓ.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj
            (op (down.obj A.left).base.left))) ⟶ _) (ULift.up t)) := by
  intro T down real B A f t hΓ s hs
  let a := (eqToIso hΓ).inv (ULift.up t)
  have ha := flatSlice_chosen_ringIso_value F site Y A t hΓ a
    ((eqToIso hΓ).inv_hom_id_apply (ULift.up t))
  have hn := ConcreteCategory.congr_hom (real.choose.hom.naturality f.op)
    (show (ringCatSheaf (T.over Y)).obj.obj (op A) from a)
  apply (real.choose.app (op B)).ringCatIsoToRingEquiv.injective
  apply ULift.ext
  exact hs.trans ((congrArg (fun x => (down.map f.left).base.left.appTop x) ha.symm).trans
    (congrArg ULift.down hn.symm))

end HodgeAtoms.Stack
