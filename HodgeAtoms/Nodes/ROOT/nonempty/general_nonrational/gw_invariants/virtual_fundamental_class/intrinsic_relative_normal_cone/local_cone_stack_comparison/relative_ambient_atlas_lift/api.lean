module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `IsRelativeAmbientAtlasLift`. -/
theorem IsRelativeAmbientAtlasLift_eq {S : StackInGroupoids.{u}} {P P' T W W' : Scheme.{u}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (q : P' ⟶ P) (f : W' ⟶ W)
    (overS : (show SS P' ⟶ S.toSchPseudofunctor from
      (schemeStackMap q).vcomp p) ≅ p') :
    IsRelativeAmbientAtlasLift p p' v x x' q f overS =
      (let b := LocallyDiscrete.mk (op W')
       let a' := (x'.app b).toFunctor.obj
         (show ULift.{u + 1} (Discrete (W' ⟶ W')) from ⟨⟨𝟙 W'⟩⟩)
       let a := (x.app b).toFunctor.obj (show ULift.{u + 1} (Discrete (W' ⟶ W)) from ⟨⟨f⟩⟩)
       ∃ (eu : a.fst = ((schemeStackMap q).app b).toFunctor.obj a'.fst)
          (ev : a.snd = a'.snd),
         a.iso.hom ≫ (v.app b).toFunctor.map (eqToHom ev) =
           (p.app b).toFunctor.map (eqToHom eu) ≫
             (overS.hom.as.app b).toNatTrans.app a'.fst ≫ a'.iso.hom) := by
  rfl

end HodgeAtoms.Stack
