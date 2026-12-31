module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import all TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

public section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory

universe u

/-- The base change morphism `g^* f_* ⟶ f'_* g'^*` of modules is the mate, under the
pullback-pushforward adjunctions of `g` and `g'`, of the identification of the two composites
of pushforwards along the sides of the square. -/
@[blueprint "AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_eq_mate"]
theorem pushforwardBaseChange_eq_mate {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} (w : CommSq g' f' f g) :
    pushforwardBaseChange w =
      (mateEquiv (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)).symm
        ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
          (pushforwardComp f' g).inv) :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
