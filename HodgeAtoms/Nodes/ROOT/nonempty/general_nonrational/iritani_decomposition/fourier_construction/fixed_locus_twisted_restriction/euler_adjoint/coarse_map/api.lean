module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
import all HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped TensorProduct Classical

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)

/-- A morphism from the stack of a scheme to a proper DM stack over a coarse
algebraic space is induced by a morphism of algebraic spaces from the scheme
to the coarse space. -/
theorem bigJFixed_euler_coarse_map {G : StackOver S} {M : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom G (StackOver.ofAlgSpace M)) (U : Over S)
    (f : StackOver.Hom (Rep(U)) G) :
    ∃ g : (Over.post AlgSpace.ofScheme).obj U ⟶ M,
      Nonempty (Pseudofunctor.StrongTrans.Modification (f.left.vcomp π.left)
        (HodgeAtoms.Stack.ofPresheafHom g.left.hom)) :=
  HodgeAtoms.Stack.exists_algSpaceHom_of_stackHom π U f

end HodgeAtoms
