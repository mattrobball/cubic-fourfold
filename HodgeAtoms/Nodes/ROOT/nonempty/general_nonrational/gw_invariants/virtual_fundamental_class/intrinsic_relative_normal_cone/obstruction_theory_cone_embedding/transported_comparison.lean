module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Good truncation comparison is natural also when the codomain complex
uses the zero morphisms of derived localization. -/
theorem transportedTruncationComparison {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {z z' : HasZeroMorphisms B}
    [@HasKernels B _ z'] [@HasCokernels B _ z']
    (W : A ⥤ B)
    [@Functor.PreservesZeroMorphisms _ _ _ _ _ z W]
    [@Functor.PreservesZeroMorphisms _ _ _ _ _ z' W]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] :
    ∃ i : goodTruncationArrow A ⋙ W.mapArrow ≅
        @Functor.mapHomologicalComplex _ _ _ _ _ _ z W _ (ComplexShape.up ℤ) ⋙
          @transportedGoodTruncationArrow B _ z z' _ _,
      ∀ K, HEq (i.app K).hom
        (@goodTruncationArrowMapIso A B _ _ _ z' _ _ _ _ W _ _ _ K).hom := by
  obtain rfl : z = z' := Subsingleton.elim _ _
  obtain ⟨i,hi⟩ := goodTruncationMapIso W
  refine ⟨i, fun K => ?_⟩
  exact heq_of_eq (congrArg Iso.hom (hi K))

end HodgeAtoms.Stack
