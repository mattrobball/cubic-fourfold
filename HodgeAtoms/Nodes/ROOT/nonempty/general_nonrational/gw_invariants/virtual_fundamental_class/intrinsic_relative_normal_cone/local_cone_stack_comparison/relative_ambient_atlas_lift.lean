module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A scheme map lifts the ambient map with its specified cell over the base stack. -/
@[blueprint "relative_ambient_atlas_lift"]
def IsRelativeAmbientAtlasLift {S : StackInGroupoids.{u}} {P P' T W W' : Scheme.{u}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (q : P' ⟶ P) (f : W' ⟶ W)
    (overS : (show SS P' ⟶ S.toSchPseudofunctor from
      (schemeStackMap q).vcomp p) ≅ p') : Prop :=
    let b := LocallyDiscrete.mk (op W')
    let a' := (x'.app b).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W' ⟶ W')) from ⟨⟨𝟙 W'⟩⟩)
    let a := (x.app b).toFunctor.obj (show ULift.{u + 1} (Discrete (W' ⟶ W)) from ⟨⟨f⟩⟩)
    ∃ (eu : a.fst = ((schemeStackMap q).app b).toFunctor.obj a'.fst)
       (ev : a.snd = a'.snd),
      a.iso.hom ≫ (v.app b).toFunctor.map (eqToHom ev) =
        (p.app b).toFunctor.map (eqToHom eu) ≫
          (overS.hom.as.app b).toNatTrans.app a'.fst ≫ a'.iso.hom

end HodgeAtoms.Stack
