module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.PicardStackDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Transition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

public section

open CategoryTheory CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An equivalence of Picard stack diagrams is fibrewise an equivalence of
categories, for both the morphism and its chosen inverse. -/
theorem diagramEquivalence_fibrewise {B : Type*} [Category* B]
    {P Q : PicardStackDiagram B} {hP : P.Transition} {hQ : Q.Transition}
    {f : P.Hom Q hP hQ} (hf : PicardStackDiagram.IsEquivalence f) :
    ∃ g : Q.Hom P hQ hP, (f.comp g).IsIsomorphic PicardStackMorphism.id ∧
      (g.comp f).IsIsomorphic PicardStackMorphism.id ∧
      ∀ X : LocallyDiscrete B, ((f.toStrongTrans.app X).toFunctor).IsEquivalence ∧
        ((g.toStrongTrans.app X).toFunctor).IsEquivalence := by
  obtain ⟨g, hg1, hg2⟩ := hf
  refine ⟨g, hg1, hg2, fun X => ⟨?_, ?_⟩⟩
  · obtain ⟨e₁, he₁, -⟩ := hg1
    obtain ⟨e₂, he₂, -⟩ := hg2
    exact Functor.IsEquivalence.mk' _ (Cat.Hom.toNatIso (@asIso _ _ _ _ (e₁.app X) (he₁ _))).symm
      (Cat.Hom.toNatIso (@asIso _ _ _ _ (e₂.app X) (he₂ _)))
  · obtain ⟨e₁, he₁, -⟩ := hg1
    obtain ⟨e₂, he₂, -⟩ := hg2
    exact Functor.IsEquivalence.mk' _ (Cat.Hom.toNatIso (@asIso _ _ _ _ (e₂.app X) (he₂ _))).symm
      (Cat.Hom.toNatIso (@asIso _ _ _ _ (e₁.app X) (he₁ _)))

/-- The transported good truncation of a complex is the good truncation of the
same complex, as an arrow. -/
theorem transportedGoodTruncationArrow_obj {A : Type*} [Category* A]
    (z z' : HasZeroMorphisms A) [hK : @HasKernels A _ z] [hC : @HasCokernels A _ z]
    [hK' : @HasKernels A _ z'] [hC' : @HasCokernels A _ z']
    (K0 : @HomologicalComplex ℤ A _ z (ComplexShape.up ℤ)) :
    (@transportedGoodTruncationArrow A _ z z' hK' hC').obj K0 =
      (@goodTruncationArrow A _ z hK hC).obj K0 := by
  obtain rfl : z = z' := Subsingleton.elim z z'
  rfl

end HodgeAtoms.Stack
