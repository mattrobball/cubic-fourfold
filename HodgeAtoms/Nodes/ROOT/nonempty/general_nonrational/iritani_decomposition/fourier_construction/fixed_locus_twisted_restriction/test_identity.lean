module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_glued
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Remove the identity chart before a test, retaining the exact arrow
of the scheme fibre used by chart evaluation. -/
theorem bigJFixed_test_identity {T : Scheme.{u}} {D : StackInGroupoids.{u}}
    (t : St[schemeStack T] ⟶ St[D]) :
    let m : St[schemeStack T] ⟶ St[schemeStack T] := schemeStackMap (𝟙 T)
    ∃ ζ : m ≫ t ≅ t, ∀ V (x y : (St[schemeStack T]).obj V) (r : x ⟶ y),
      ∃ β : (m.app V).toFunctor.obj x ⟶ y,
        ((m ≫ t).app V).toFunctor.map r ≫ cellAt ζ.hom V y =
          (t.app V).toFunctor.map β := by
  intro m
  let a : m ≅ 𝟙 _ := eqToIso schemeStackMap_id_eq
  refine ⟨(a ▷ᵢ t) ≪≫ (λ_ t),fun V x y r =>
    ⟨(m.app V).toFunctor.map r ≫ cellAt a.hom V y, ?_⟩⟩
  rw [cellAt_trans_hom, cellAt_whiskerRightIso_hom, CategoryTheory.Functor.map_comp]
  erw [Category.comp_id]
  rfl
end HodgeAtoms.Stack
