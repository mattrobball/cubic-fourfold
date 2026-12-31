module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Marked prestable curve families with algebraic-space total spaces

The owner's middle form (move 11, Choice 9): an `n`-marked prestable curve family over a scheme
`T` is an algebraic space over `T` with `n` sections that is, etale-locally on `T`, a TauCeti
`PointedPrestableFamily`. Stated over all schemes (no base field), at any universe.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- An `n`-marked prestable curve family over a scheme `T`: an algebraic space `space` over `T`
(an object of Mathlib's `Over` in TauCeti's category of algebraic spaces) with `n` sections
`marking i` of its structure map, such that for some etale cover `(V_i ⟶ T)_i` of `T`
(Mathlib's `Scheme.Cover` for the etale precoverage), the pullback of `space` to each `V_i` is
isomorphic over `V_i` to the total space of a TauCeti `PointedPrestableFamily` over `V_i`, by an
isomorphism taking the pulled-back markings to the markings of that family. -/
@[blueprint "def.stack_layer.marked_curve_family"]
structure MarkedCurveFamily (T : Scheme.{u}) (n : ℕ) where
  /-- The total space, an algebraic space over `T`. -/
  space : Over (AlgSpace.ofScheme.obj T)
  /-- The markings. -/
  marking : Fin n → (AlgSpace.ofScheme.obj T ⟶ space.left)
  /-- Each marking is a section of the structure map. -/
  marking_comp_hom : ∀ i, marking i ≫ space.hom = 𝟙 _
  /-- Etale-locally on `T`, the family is a TauCeti pointed prestable family. -/
  etaleLocally : ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ i : 𝒰.I₀,
    ∃ (P : PointedPrestableFamily (𝒰.X i) n)
      (e : pullback space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj P.total),
      e.hom ≫ yoneda.map P.toBase = pullback.snd _ _ ∧
      ∀ j, yoneda.map (P.marking j) ≫ e.inv ≫ pullback.fst _ _ =
        yoneda.map (𝒰.f i) ≫ (marking j).hom

end Stack

end HodgeAtoms
