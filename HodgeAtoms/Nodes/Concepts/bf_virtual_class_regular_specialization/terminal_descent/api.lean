module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}




theorem regularSpecialization_pointMapBase {W : RelativeConeEmbeddingChart p}
    {C : RelativeConeEmbeddingChart p'} {ambient : (C.P ⟶ W.P) → Prop} (sq : RelativeChartSquare (g := g) (i := i) e W C ambient) :
    sq.pointMap.base = sq.h := by
  unfold RelativeChartSquare.pointMap
  exact Eq.refl sq.h

end HodgeAtoms.Stack
