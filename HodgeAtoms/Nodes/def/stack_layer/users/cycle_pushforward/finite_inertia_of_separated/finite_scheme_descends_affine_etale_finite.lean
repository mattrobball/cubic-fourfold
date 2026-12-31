module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- In a cartesian square with `f` on top, `g` on the left, `p` on the right, and `fBottom` on
    the bottom, finiteness of `f` implies finiteness of `fBottom` when `p` is surjective, flat, and
    locally of finite presentation. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.finite"]
theorem finite_of_isPullback_of_isFinite
    {S S' X X' : Scheme.{u}} {p : S' ⟶ S}
    {f : X ⟶ S'} {g : X ⟶ X'} {fBottom : X' ⟶ S}
    (hp : Surjective p) (hflat : Flat p)
    (hlfp : LocallyOfFinitePresentation p)
    (hpb : IsPullback f g p fBottom) (hfinite : IsFinite f) :
    IsFinite fBottom := by
  letI : Surjective p := hp
  letI : Flat p := hflat
  letI : LocallyOfFinitePresentation p := hlfp
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hpb
    ⟨⟨hp, hflat⟩, hlfp⟩ hfinite

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
