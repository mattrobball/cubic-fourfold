module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `q` be a point of the Čech site of a smooth atlas of `X` with an element over an object `U`
that lifts to the étale chart `V` of `X`. Then the image of `q` in the small étale site of `X` has
an element over `V`. -/
theorem nonempty_targetSitePoint_fiber_of_lift
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (s : SmoothAtlas X.toSchPseudofunctor)
    (q : (SimplicialSpaceEtaleSite.topology
      (representedSmoothCech X hX.isAlgebraicStack s)).Point.{1})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (h : ∃ U : SimplicialSpaceEtaleSite (representedSmoothCech X hX.isAlgebraicStack s),
      Nonempty (q.fiber.obj U) ∧
      Nonempty (relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) s U V))
    (f : Stacks.Sheaves.RingedToposModules.RingedToposHom
      ⟨SimplicialSpaceEtaleSite (representedSmoothCech X hX.isAlgebraicStack s),
        SimplicialSpaceEtaleSite.topology (representedSmoothCech X hX.isAlgebraicStack s),
        SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack s)⟩
      ⟨AlgebraicSpaceEtaleObject X.toSchPseudofunctor, etaleTopology X.toSchPseudofunctor,
        structureSheafCommRing X.toSchPseudofunctor⟩)
    (hf : f.toToposHom.inverseImage =
      (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) s hX).geometric.L) :
    Nonempty ((Stacks.Sheaves.StalkPullback.targetSitePoint.{1, 1, 1, 1, 1} f q).fiber.obj V) := by
  obtain ⟨U, ⟨z⟩, ⟨l⟩⟩ := h
  let p := Stacks.Sheaves.StalkPullback.targetSitePoint.{1, 1, 1, 1, 1} f q
  let y : Sheaf (etaleTopology X.toSchPseudofunctor) (Type 1) :=
    (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type 1)).obj (yoneda.obj V)
  let e1 : p.fiber.obj V ≅ p.presheafFiber.obj (yoneda.obj V) :=
    (p.shrinkYonedaCompPresheafFiberIso.app V).symm ≪≫
      p.presheafFiber.mapIso (shrinkYonedaIsoYoneda.app V)
  let e2 : p.presheafFiber.obj (yoneda.obj V) ≅ p.sheafFiber.obj y :=
    (p.presheafToSheafCompSheafFiberIso (Type 1)).symm.app (yoneda.obj V)
  let e3 : p.sheafFiber.obj y ≅ q.sheafFiber.obj
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) s hX).geometric.L.obj y) :=
    (Stacks.Sheaves.StalkPullback.targetSitePointStalkIso.{1, 1, 1, 1, 1} f q).app y ≪≫
      eqToIso (congrArg (fun F => (F ⋙ q.sheafFiber).obj y) hf)
  let P := relativeCechEtalePullbackRepresentable hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) s V
  let e4 : q.sheafFiber.obj
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) s hX).geometric.L.obj y) ≅ q.presheafFiber.obj P :=
    q.presheafFiber.mapIso (relativeCechLiftIdentification hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) s hX V)
  let c : q.presheafFiber.obj P := (q.toPresheafFiber (A := Type 1) U z P) l
  exact ⟨(e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).inv c⟩

end HodgeAtoms.Stack
