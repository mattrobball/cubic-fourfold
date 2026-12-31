module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Nodes.Concepts

universe u

/-- A module sheaf on `X` is flat over the base `Y` along `f : X ⟶ Y` when, for every
affine open `V` of `Y`, the stalks of its pullback to `X ×_Y Spec Γ(V, 𝒪_Y)` are flat
modules over `Γ(V, 𝒪_Y)`. This is the `S`-flat notion of Stacks Project, Perfect,
Relatively perfect objects (Lieblich form). -/
@[blueprint "scheme_is_flat_over_base"]
def isFlatOverBase {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ObjectProperty X.Modules := fun M =>
  ∀ (V : Y.Opens) (hV : IsAffineOpen V),
    letI : (pullback hV.fromSpec f).Over (Spec (.of Γ(Y, V))) :=
      ⟨pullback.fst hV.fromSpec f⟩
    ∀ (x : ↥(pullback hV.fromSpec f)),
      letI : Module (Γ(Y, V))
        (((Scheme.Modules.pullback (pullback.snd hV.fromSpec f)).obj M).presheaf.stalk x) :=
          ((Scheme.Modules.pullback (pullback.snd hV.fromSpec f)).obj M).stalkBaseModule x
            (Γ(Y, V))
      Module.Flat (Γ(Y, V))
        (((Scheme.Modules.pullback (pullback.snd hV.fromSpec f)).obj M).presheaf.stalk x)

end HodgeAtoms.Nodes.Concepts

end
