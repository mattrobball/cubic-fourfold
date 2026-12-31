module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
public import StacksFrontier.CategoryTheory.Localization.Monoidal.FunctorBraided

public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

/-- Check a braided localization on the tensorators of the representatives. -/
theorem preservesBraidingOfTensoratorDescent
    {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory B]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [BraidedCategory B]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [lm : L.Monoidal]
    (F : D ⥤ E) (S : C ⥤ B) (R : B ⥤ E) [sm : S.Monoidal] [rm : R.Monoidal] [W.ContainsIdentities]
    [Localization.Lifting L W (S ⋙ R) F] (m : F.Monoidal)
    (h : ∀ X Y, @Functor.LaxMonoidal.μ _ _ _ _ _ _ F m.toLaxMonoidal (L.obj X) (L.obj Y) =
      ((Localization.Lifting.iso L W (S ⋙ R) F).hom.app X ⊗ₘ
        (Localization.Lifting.iso L W (S ⋙ R) F).hom.app Y) ≫
      Functor.LaxMonoidal.μ (S ⋙ R) X Y ≫ (Localization.Lifting.iso L W (S ⋙ R) F).inv.app (X ⊗ Y) ≫
        F.map (Functor.OplaxMonoidal.δ L X Y))
    (hL : ∀ X Y, PreservesBraidingAt L lm X Y)
    (hS : ∀ X Y, PreservesBraidingAt S sm X Y)
    (hR : ∀ X Y, PreservesBraidingAt R rm X Y) :
    ∀ X Y, PreservesBraidingAt F m X Y := by
  letI : L.Braided := { toMonoidal := lm, braided := hL }
  letI : S.Braided := { toMonoidal := sm, braided := hS }
  letI : R.Braided := { toMonoidal := rm, braided := hR }
  intro X Y
  letI := m
  have := Localization.essSurj L W
  refine Stacks.CategoryTheory.Functor.LaxMonoidal.braided_of_iso F
    (L.objObjPreimageIso X) (L.objObjPreimageIso Y) ?_
  rw [h, h, ← Localization.Monoidal.functorMonoidalOfComp_μ,
    ← Localization.Monoidal.functorMonoidalOfComp_μ]
  exact (Stacks.CategoryTheory.Localization.Monoidal.functorBraidedOfComp L W F (S ⋙ R)).braided _ _

end HodgeAtoms
