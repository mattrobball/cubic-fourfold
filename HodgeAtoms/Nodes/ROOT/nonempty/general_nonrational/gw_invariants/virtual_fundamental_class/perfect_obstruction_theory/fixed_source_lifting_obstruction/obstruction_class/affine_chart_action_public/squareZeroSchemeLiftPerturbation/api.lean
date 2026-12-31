module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

variable {B T T' Y : Scheme.{u}}
    (i : T ⟶ T') (q : Y ⟶ B)

/-- To prove `liftPerturbation`, it suffices to give the inclusions and the
ideal section at every target open, lifted open and section. -/
theorem liftPerturbation_intro
    {V V' : Scheme.{u}} {k : V ⟶ V'} {I : V'.IdealSheafData}
    {a : V ⟶ Y} {g g' : V' ⟶ Y}
    {θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf}
    (h : ∀ (U : Y.Opens) (W : V'.Opens) (hU : k ⁻¹ᵁ W ≤ a ⁻¹ᵁ U) (x : Γ(Y, U)),
      let Ω := (HodgeAtoms.schemeDifferentialPair q).1
      let dx := ((Scheme.Modules.pullback a).obj Ω).val.map (homOfLE hU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app Ω).app U
          ((HodgeAtoms.schemeDifferentialPair q).2.d x))
      ∃ (hg : W ≤ g ⁻¹ᵁ U) (hg' : W ≤ g' ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
        g'.appLE U W hg' x = g.appLE U W hg x + (show Γ(V', W) from I.sheafι.app W v) ∧
          ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v =
            θ.app (k ⁻¹ᵁ W) dx) :
    liftPerturbation q k I a g g' θ :=
  h

end HodgeAtoms.Stack
