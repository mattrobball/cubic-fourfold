module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory MonoidalCategory

universe u v

/-- The projection morphism associated to a monoidal functor `L` with right
adjoint `R`, for arbitrary objects `M` and `E`.  In the derived sheaf setting,
specialize `L` to `CategoryTheory.Sheaf.ringedToposTotalLeftPullback`, the
right-derived direct image of `CategoryTheory.Sheaf.moduleDirectImage`
described by `rightDerivedFunctorUniversalProperty`, and the derived tensor
product and symmetric monoidal structure supplied by `derivedTensorBifunctor`
and `derived_symmetric_monoidal_tensor`.  The morphism is the adjunction
transpose of the pullback monoidal comparison followed by the adjunction
counit.  This names the morphism only; whether it is an isomorphism is a
separate assertion. -/
@[blueprint "change.db966ea4a4073e58ef0fe8ff"]
noncomputable def HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula
    {C : Type u} {D : Type v}
    [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal]
    (R : D ⥤ C) (adj : L ⊣ R)
    (M : D) (E : C) : R.obj M ⊗ E ⟶ R.obj (M ⊗ L.obj E) :=
  adj.homEquiv (R.obj M ⊗ E) (M ⊗ L.obj E)
    ((Functor.Monoidal.μIso L (R.obj M) E).symm.hom ≫
      (adj.counit.app M ⊗ₘ 𝟙 (L.obj E)))

end
