module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct

/-!
# API for `groupSchemeActionProduct`

The group-scheme factor of an object of the product stack `G × Y` is a morphism to `G`. It is
invariant under morphisms in a fibre and is pulled back by precomposition.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism in a fibre of the product stack `G × Y` does not change the group-scheme factor. -/
@[blueprint "HodgeAtoms.Stack.groupSchemeActionProduct_fst_eq_of_hom"]
theorem groupSchemeActionProduct_fst_eq_of_hom {S : Scheme.{u}} {G : Over S} {Y : StackOver S}
    {T : Scheme.{u}ᵒᵖ} {a b : (groupSchemeActionProduct G Y).X.toSchPseudofunctor.obj ⟨T⟩}
    (h : a ⟶ b) : a.fst.down.as = b.fst.down.as :=
  Discrete.eq_of_hom h.fst

/-- Pulling an object of the product stack `G × Y` back along `T₂ → T₁` precomposes its
group-scheme factor. -/
@[blueprint "HodgeAtoms.Stack.groupSchemeActionProduct_map_fst"]
theorem groupSchemeActionProduct_map_fst {S : Scheme.{u}} {G : Over S} {Y : StackOver S}
    {T₁ T₂ : Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂)
    (a : (groupSchemeActionProduct G Y).X.toSchPseudofunctor.obj ⟨T₁⟩) :
    (((groupSchemeActionProduct G Y).X.toSchPseudofunctor.map f.toLoc).toFunctor.obj a).fst.down.as =
      f.unop ≫ a.fst.down.as :=
  rfl

end HodgeAtoms.Stack
