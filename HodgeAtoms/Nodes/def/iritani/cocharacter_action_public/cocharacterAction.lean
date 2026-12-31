module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingAction

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

set_option quotPrecheck false

/-- Pull back a module action of the standard rank-one torus over a base scheme `S` along the
`t`-th power endomorphism `u ↦ u^t`. -/
@[instance_reducible, blueprint "cocharacter_action"]
noncomputable def cocharacterAction {S : Scheme.{u}} {W : Over S}
    (act : ModObj (standardProjectiveLineScalingAction S).1.X W) (t : ℤ) :
    ModObj (standardProjectiveLineScalingAction S).1.X W :=
  let Z := Spec (CommRingCat.of (ULift.{u} ℤ))
  let f : S ⟶ Z := specULiftZIsTerminal.{u}.from S
  let F := Over.pullback f
  let powZ := TauCeti.SplitTorus.powEnd (ULift.{u} ℤ) (ULift.{u} (Fin 1)) t
  let φ : (standardProjectiveLineScalingAction S).1.X ⟶
      (standardProjectiveLineScalingAction S).1.X :=
    (F.mapGrp.map powZ).hom.hom
  letI : IsMonHom φ := inferInstance
  letI : ModObj (standardProjectiveLineScalingAction S).1.X W := act
  CategoryTheory.Mod.scalarRestriction φ W


end HodgeAtoms
