module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of a line identification along an equality of base-change morphisms: if the
identification of the pullback of `line` along `n` with `line'` is compatible with the
inclusions and the pullback-composition comparisons, then the identification along
`m = n` is compatible along the composite equality. -/
theorem taut_transport {W Z Y Y' : StackInGroupoids.{u}}
    {m n : W ⟶ Z} (hmn : m = n) {q : Z ⟶ Y} {q' : W ⟶ Y'} {u : Y' ⟶ Y}
    (F : StackFiniteLocallyFreeModule Y)
    {line : StackFiniteLocallyFreeModule Z}
    (incl : line.carrier ⟶ (stackFiniteLocallyFree_pullback q F).carrier)
    {line' : StackFiniteLocallyFreeModule W}
    (incl' : line'.carrier ⟶
      (stackFiniteLocallyFree_pullback q' (stackFiniteLocallyFree_pullback u F)).carrier)
    (hsq : n ≫ q = q' ≫ u)
    (h : ∃ hLine : (stackFiniteLocallyFree_pullback n line).carrier ≅ line'.carrier,
      hLine.inv ≫ stackFiniteLocallyFree_pullbackMap n incl ≫
        (stackFiniteLocallyFree_pullbackCompIso n q F).hom ≫
        eqToHom (congrArg (fun t => (stackFiniteLocallyFree_pullback t F).carrier) hsq) ≫
        (stackFiniteLocallyFree_pullbackCompIso q' u F).inv = incl') :
    ∃ hLine : (stackFiniteLocallyFree_pullback m line).carrier ≅ line'.carrier,
      hLine.inv ≫ stackFiniteLocallyFree_pullbackMap m incl ≫
        (stackFiniteLocallyFree_pullbackCompIso m q F).hom ≫
        eqToHom (congrArg (fun t => (stackFiniteLocallyFree_pullback t F).carrier)
          ((congrArg (· ≫ q) hmn).trans hsq)) ≫
        (stackFiniteLocallyFree_pullbackCompIso q' u F).inv = incl' := by
  obtain ⟨hLine, hLineEq⟩ := h
  cases hmn
  exact ⟨hLine, hLineEq⟩

end HodgeAtoms.Stack
