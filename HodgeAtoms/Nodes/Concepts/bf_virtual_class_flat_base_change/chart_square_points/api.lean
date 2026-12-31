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




/-- Split the point map into the comparison in the fibre and a map of scheme points. -/
theorem pointMap_as_pair {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
    ∃ β : (⟨W'.U, ((HodgeAtoms.schemeStackMap sq.h).app ⟨op W'.U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 W'.U)))⟩ : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩, sq.pointMap =
        (ι X.toSchPseudofunctor W'.U).map
          ((sq.c₁.hom.as.app ⟨op W'.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 W'.U)))) ≫
        (Pseudofunctor.CoGrothendieck.map W.toSource).map β := by
  refine ⟨⟨sq.h, eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
    ((Category.id_comp sq.h).trans (Category.comp_id sq.h).symm))⟩, ?_⟩
  exact (ι_map_comp_cgHom sq.h _ _).symm

open scoped AlgebraicGeometry

theorem RelativeChartSquare.conormalSection_def {W : RelativeConeEmbeddingChart p}
    {W' : RelativeConeEmbeddingChart p'} {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    ∀ w : Γ(W.i.conormal.obj, ⊤), sq.conormalSection w =
      Scheme.Modules.Hom.app (conormalCartesianMap sq.isPullback) ⊤
        (sq.h.pullbackSections W.i.conormal.obj ⊤ w) := by
  intros
  rfl

end HodgeAtoms.Stack
