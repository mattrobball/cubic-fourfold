module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms of étale module sheaves induce the corresponding morphisms of Zariski realizations. -/
@[blueprint "scheme_etale_zariski_module_presheaf_map"]
theorem schemeEtaleZariskiModulePresheafMap {P : Scheme.{u}}
    {M M' : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (f : M ⟶ M') :
    ∃ g : schemeEtaleZariskiModulePresheaf P M ⟶ schemeEtaleZariskiModulePresheaf P M',
      ∀ (U : P.Opens)
        (x : ((Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj M).val.obj
            (op (AsSmall.equiv.functor.obj U))),
        g.app (op U) x = ((Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).map f).val.app
            (op (AsSmall.equiv.functor.obj U)) x := by
  have hlin : ∀ (V : (AsSmall.{u + 1} P.Opens)ᵒᵖ)
      (s : (ringCatSheaf (SchemeEtaleZariski.zariskiLiftedCommRingSheaf P).1).obj.obj V)
      (t : ↑(((Sheaf.moduleDirectImage
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj M).val.obj V)),
      ((Sheaf.moduleDirectImage
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).map f).val.app V (s • t)
      = s • ((Sheaf.moduleDirectImage
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).map f).val.app V t := by
    intro V s t
    simp
  refine ⟨PresheafOfModules.homMk
    (⟨fun W =>
      ((PresheafOfModules.toPresheaf _).map
        ((Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).map f).val).app
        (AsSmall.equiv.functor.op.obj W),
      fun {W W'} g =>
      ((PresheafOfModules.toPresheaf _).map
        ((Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).map f).val).naturality
        (AsSmall.equiv.functor.op.map g)⟩ :
      (schemeEtaleZariskiModulePresheaf P M).presheaf ⟶
        (schemeEtaleZariskiModulePresheaf P M').presheaf) ?hlin, ?_⟩
  intro W r m
  exact hlin _ _ _
  intro U x
  rfl

end HodgeAtoms.Stack
