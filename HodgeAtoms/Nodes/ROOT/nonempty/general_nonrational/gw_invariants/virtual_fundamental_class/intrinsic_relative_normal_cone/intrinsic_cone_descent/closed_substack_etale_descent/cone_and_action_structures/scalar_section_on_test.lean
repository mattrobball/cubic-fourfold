module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option maxHeartbeats 1000000 in
/-- At a test scheme `T`, insert a scalar function on `T` in the action domain.
The point over `X` is its image under `πZ` and the comparison in `X(T)` is the identity. -/
@[blueprint "cone_scalar_section_on_test"]
def scalarSectionOnTest {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (T : Scheme.{u}) (s : Γ(T, ⊤)) :
    Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ (actionDomain X Z πZ πX).obj ⟨op T⟩ := by
  let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
  let line := schemeStack (AffineSpace PUnit.{u + 1} S)
  let p := (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)).app b |>.toFunctor
  let q := (πX.app b).toFunctor
  let r := (πZ.app b).toFunctor
  let a : X.toSchPseudofunctor.obj b ⥤ line.toSchPseudofunctor.obj b :=
    q ⋙ (discreteCat.{u, u + 1}.map (↾fun t : T ⟶ S =>
      AffineSpace.homOfVector t (fun _ : PUnit.{u + 1} => s))).toFunctor
  let liftX := (CatCommSqOver.toFunctorToCategoricalPullback p q _).obj
    { fst := a
      snd := 𝟭 _
      iso := NatIso.ofComponents
        (fun x => ULift.upFunctor.mapIso
          (Discrete.eqToIso' (AffineSpace.homOfVector_over (q.obj x).down.as _)))
        (fun {x y} _ =>
          Discrete.hom_eq (X := (p.obj (a.obj x)).down) (Y := (q.obj y).down)) }
  exact (CatCommSqOver.toFunctorToCategoricalPullback (π₂ p q) r _).obj
    { fst := r ⋙ liftX
      snd := 𝟭 _
      iso := Iso.refl _ }

end HodgeAtoms.Cones
