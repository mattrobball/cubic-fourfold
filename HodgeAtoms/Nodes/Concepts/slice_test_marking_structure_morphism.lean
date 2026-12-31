module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (forget)

universe u v w z u' v'

/-- A comparison on total diagrams with its correct marking on tests
also respects the structural arrows of the corresponding slice objects. -/
@[blueprint "slice_test_marking_structure_morphism"]
theorem sliceTestMarkingStructureMorphism {C : Type u} [Category.{v} C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w,z}) {D : Type u'} [Category.{v'} D]
    (V : D ⥤ (sliceExtension F).CoGrothendieck) (W : D ⥤ F.CoGrothendieck)
    (j : V ⋙ sliceExtensionTotalComparison F ≅ W)
    (θ : W ⋙ totalProj F ≅ V ⋙ forget (sliceExtension F))
    (h : ∀ x, (totalProj F).map (j.hom.app x) ≫ θ.hom.app x =
      (sliceExtensionTotalComparisonProjection F).hom.app (V.obj x)) :
    ∀ x, θ.hom.app x ≫ SliceExtension.g (V.obj x).fiber = (W.obj x).base.hom := by
  have structural {T : C} (a : (totalProj F).Fiber T) :
      eqToHom a.2 ≫ SliceExtension.g a = a.val.base.hom := by
    rcases a with ⟨y,hy⟩
    subst T
    exact Category.id_comp _
  intro x
  let π := totalProj F
  let l := (j.app x).hom
  let : IsIso (π.map l) := π.map_isIso l
  apply (cancel_epi (π.map l)).mp
  rw [← Category.assoc, show π.map l ≫ θ.hom.app x = _ from h x]
  change eqToHom (V.obj x).fiber.2 ≫ SliceExtension.g (V.obj x).fiber =
    l.base.left ≫ (W.obj x).base.hom
  exact (structural (V.obj x).fiber).trans (Over.w l.base).symm

end HodgeAtoms.Stack
