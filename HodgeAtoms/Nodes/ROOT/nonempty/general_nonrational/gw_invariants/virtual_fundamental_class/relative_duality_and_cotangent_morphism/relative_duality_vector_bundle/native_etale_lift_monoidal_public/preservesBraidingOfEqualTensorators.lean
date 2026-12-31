module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
public import StacksFrontier.CategoryTheory.Localization.Monoidal.FunctorBraided

public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

/-- Tensorators on representatives of an essentially surjective functor determine
whether a given monoidal structure preserves braiding. -/
theorem preservesBraidingOfEqualTensorators
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory D] [BraidedCategory E]
    (L : C ⥤ D) [L.EssSurj] (F : D ⥤ E) (m n : F.Monoidal)
    (h : ∀ X Y, @Functor.LaxMonoidal.μ _ _ _ _ _ _ F m.toLaxMonoidal (L.obj X) (L.obj Y) =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ F n.toLaxMonoidal (L.obj X) (L.obj Y))
    (hn : ∀ X Y, PreservesBraidingAt F n X Y) :
    ∀ X Y, PreservesBraidingAt F m X Y := by
  letI := m
  intro X Y
  refine Stacks.CategoryTheory.Functor.LaxMonoidal.braided_of_iso F
    (L.objObjPreimageIso X) (L.objObjPreimageIso Y) ?_
  rw [h, h]
  exact hn _ _

end HodgeAtoms
