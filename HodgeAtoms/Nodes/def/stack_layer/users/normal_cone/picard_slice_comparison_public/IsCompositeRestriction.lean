module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Compatibility of direct and successive base restrictions: precomposing the
successive composite with the canonical reindexing comparison `reindexCompComparison`
(identity components with canonical monoidal and coherence data) makes it isomorphic
to the direct morphism. -/
def IsCompositeRestriction {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
    (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B}
    {Q : PicardStackDiagram B'} {R S : PicardStackDiagram B''}
    {hP : P.Transition} {hQ : Q.Transition} {hR : R.Transition} {hS : S.Transition}
    (first : (P.reindex k).Hom Q (reindexTransition k hP) hQ)
    (second : (Q.reindex l).Hom R (reindexTransition l hQ) hR)
    (changeComplex : R.Hom S hR hS)
    (direct : (P.reindex (l ⋙ k)).Hom S (reindexTransition (l ⋙ k) hP) hS) : Prop :=
  let successive := (((reindexCompComparison k l).comp (first.reindex l)).comp second).comp
    changeComplex
  successive.IsIsomorphic direct

end HodgeAtoms.Stack.PicardStackDiagram
