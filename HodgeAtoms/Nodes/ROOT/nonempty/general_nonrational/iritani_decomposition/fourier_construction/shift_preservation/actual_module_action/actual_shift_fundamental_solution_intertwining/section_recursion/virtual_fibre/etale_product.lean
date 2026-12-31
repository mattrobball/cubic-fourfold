module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A morphism `f : X ⟶ Y` of schemes over `S` is étale locally on `Y` a product when there are a scheme `F`
over `S` and a surjective étale morphism `L ⟶ Y` such that the base change of `X` to `L` is isomorphic over
`L` to the product of `F` and `L` over `S`. -/
@[blueprint "etale_locally_product"]
structure IsEtaleLocallyProduct {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ S) : Prop where
  /-- The fibre, the étale cover and the isomorphism with the product. -/
  exists_product : ∃ (F L : Scheme.{u}) (q : F ⟶ S) (l : L ⟶ Y), Etale l ∧ Surjective l ∧
    ∃ z : pullback q (l ≫ p) ≅ pullback f l, z.hom ≫ pullback.snd f l = pullback.snd q (l ≫ p)

end HodgeAtoms
