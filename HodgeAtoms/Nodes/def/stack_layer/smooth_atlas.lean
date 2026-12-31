module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

/-! # Smooth atlases

A smooth atlas of a pseudofunctor `F` on all schemes (TauCeti's `SchPseudofunctor`, any
universe, no base): a scheme `U` and a strong transformation `h_U ⟶ F` that is representable by
algebraic spaces, smooth and surjective. For a stack in groupoids `X`, apply it to
`X.toSchPseudofunctor`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A smooth atlas of a pseudofunctor `F` on all schemes: a scheme `U` and a strong
transformation `map : h_U ⟶ F` from the stack of `U` that is representable by algebraic spaces
with smooth projections and with surjective projections, each read on étale presentations. -/
@[blueprint "def.stack_layer.smooth_atlas"]
structure SmoothAtlas (F : SchPseudofunctor.{u}) where
  /-- The atlas scheme. -/
  U : Scheme.{u}
  /-- The map from the stack of `U` to `F`. -/
  map : (schemeStack U).toSchPseudofunctor.StrongTrans F
  /-- The map is representable by algebraic spaces with smooth projections. -/
  isSmooth : IsRepresentableWith (HoldsViaSome @Smooth) map
  /-- The map is representable by algebraic spaces with surjective projections. -/
  isSurjective : IsRepresentableWith (HoldsViaSome @Surjective) map

end HodgeAtoms.Stack
