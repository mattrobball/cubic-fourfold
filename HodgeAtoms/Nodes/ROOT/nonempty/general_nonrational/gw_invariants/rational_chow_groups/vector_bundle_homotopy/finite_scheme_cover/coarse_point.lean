module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u

/-- The coarse point of the restriction of an object is the restriction of its coarse point. -/
theorem coarsePt_map {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (π : StackInGroupoids.Hom X (ofAlgSpace M)) {W' W : Scheme.{u}} (g : W' ⟶ W)
    (x : X.toSchPseudofunctor.obj (.mk (op W))) :
    pt M.obj ((π.app ⟨op W'⟩).toFunctor.obj
      ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) =
      M.obj.map g.op (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x)) :=
  (hom_eq M.obj ((Cat.Hom.toNatIso (π.naturality g.op.toLoc)).hom.app x))

/-- The coarse point of the value of `a : h_W ⟶ X` at `g : T ⟶ W` is the restriction along `g` of
its value at the identity of `W`. -/
theorem coarsePt_app {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (π : StackInGroupoids.Hom X (ofAlgSpace M)) {T W : Scheme.{u}} (g : T ⟶ W)
    (a : StackInGroupoids.Hom (schemeStack W) X) :
    pt M.obj ((π.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj (mapObj g))) =
      M.obj.map g.op (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj
        ((a.app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))))) := by
  rw [← coarsePt_map]
  have h := hom_eq M.obj ((π.app ⟨op T⟩).toFunctor.map (appCompIso a g (𝟙 W)).hom)
  rwa [Category.comp_id] at h

/-- The structure map of an object of a stack over `B` factors through its coarse point. -/
theorem str_eq_coarsePt {B : Scheme.{u}} {X : StackOver B} {M : Over (AlgSpace.ofScheme.obj B)}
    (π : StackOver.Hom X (StackOver.ofAlgSpace M)) {T : Scheme.{u}}
    (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
    X.str x = M.hom.hom.app (op T) (pt M.left.obj ((π.left.app ⟨op T⟩).toFunctor.obj x)) :=
  (StackOver.Hom.str_app π T x).symm.trans (StackOver.ofAlgSpace_str M _)

end HodgeAtoms.Stack
