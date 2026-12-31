module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The ambient comparison cells agree on all test schemes mapping into the closed source. -/
@[blueprint "relative_ambient_cells_agree"]
structure RelativeAmbientCellsAgree
    {S : StackInGroupoids.{u}} {P P' : Scheme.{u}}
    {p : SS P ⟶ S.toSchPseudofunctor} {p' : SS P' ⟶ S.toSchPseudofunctor}
    {U' : Scheme.{u}} (i' : U' ⟶ P')
    (q₀ q₁ : P' ⟶ P)
    (cell₀ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₀).vcomp p) ≅ p')
    (cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p') : Prop where
  /-- Agreement of the two cells at a test point of the closed source. -/
  app_eq :
    ∀ (T : Scheme.{u}) (t : T ⟶ U'),
      let b := LocallyDiscrete.mk (op T)
      let x := (show ULift.{u + 1} (Discrete (T ⟶ P')) from ⟨⟨t ≫ i'⟩⟩)
      let x₀ := ((schemeStackMap q₀).app b).toFunctor.obj x
      let x₁ := ((schemeStackMap q₁).app b).toFunctor.obj x
      ∃ e : x₀ = x₁,
        (cell₀.hom.as.app b).toNatTrans.app x =
          (p.app b).toFunctor.map (eqToHom e) ≫ (cell₁.hom.as.app b).toNatTrans.app x

end HodgeAtoms.Stack
