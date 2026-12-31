module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str

/-! # Stacks smooth over a base scheme

A stack `𝒳` over a scheme `S` (any scheme, any universe) is smooth over `S` when some smooth
atlas `h_U ⟶ 𝒳` has its atlas scheme `U` smooth over `S`, by the structure map `U ⟶ S` of the
object of `𝒳` over `U` that the atlas map sends `id_U` to.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A stack `𝒳` over `S` is smooth over `S`: some smooth atlas `A : h_U ⟶ 𝒳` has `U` smooth over
`S`, where `U ⟶ S` is the structure map of the object `A(id_U)` of `𝒳` over `U`. -/
@[blueprint "def.stack_layer.smooth_over"]
def IsSmoothOver {S : Scheme.{u}} (𝒳 : StackOver S) : Prop :=
  ∃ A : SmoothAtlas 𝒳.X.toSchPseudofunctor,
    Smooth (𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))

end HodgeAtoms.Stack
