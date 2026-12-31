module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

@[simp]
theorem algebraicSpaceStackMap_pt_app {V W : AlgSpace.{u}} (f : V ⟶ W)
    (T : Scheme.{u})
    (x : (ofAlgSpace V).toSchPseudofunctor.obj (.mk (Opposite.op T))) :
    pt (AlgSpace.toPresheaf.obj W)
      (((algebraicSpaceStackMap f).app (.mk (Opposite.op T))).toFunctor.obj x) =
        f.hom.app (Opposite.op T) (pt (AlgSpace.toPresheaf.obj V) x) := by
  change Pseudofunctor.ofPresheaf.objEquiv
      (P := AlgSpace.toPresheaf.obj W) (Opposite.op T)
      (((Pseudofunctor.ofPresheafMap f.hom).app (.mk (Opposite.op T))).toFunctor.obj x) = _
  exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj f.hom x

end HodgeAtoms.Stack
