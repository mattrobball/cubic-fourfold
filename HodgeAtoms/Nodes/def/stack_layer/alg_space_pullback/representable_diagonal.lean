module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# The diagonal of a fibre product of presheaves with representable diagonal

If `X` and `Y` are presheaves on schemes whose diagonals are representable by schemes, then for
any presheaf `Z` and morphisms `f : X ⟶ Z`, `g : Y ⟶ Z`, the fibre product `X ×_Z Y` has
representable diagonal (Stacks Project, Lemma 65.7.2 (04T8), diagonal part).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MorphismProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- If `X` and `Y` are presheaves on schemes with representable diagonal, then for every
presheaf `Z` and morphisms `f : X ⟶ Z`, `g : Y ⟶ Z`, the fibre product presheaf `X ×_Z Y` has
representable diagonal. -/
@[blueprint "def.stack_layer.alg_space_pullback.representable_diagonal"]
theorem representableDiagonal_pullback {X Y Z : SchemePresheaf.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : RepresentableDiagonal X) (hY : RepresentableDiagonal Y) :
    RepresentableDiagonal (pullback f g) := by
  -- A morphism `f` is representable as soon as `f ≫ g` is and the diagonal of `g` is.
  have : (yoneda (C := Scheme.{u})).relativelyRepresentable.HasOfPostcompProperty
      (yoneda (C := Scheme.{u})).relativelyRepresentable.diagonal :=
    (hasOfPostcompProperty_iff_le_diagonal).2 le_rfl
  -- The relative diagonal `Y ⟶ Y ×_Z Y` is representable: composed with the monomorphism
  -- `Y ×_Z Y ⟶ Y ⨯ Y` (whose diagonal is an isomorphism) it is the diagonal of `Y`.
  have hdg : (yoneda (C := Scheme.{u})).relativelyRepresentable.diagonal g := by
    let m : pullback g g ⟶ Y ⨯ Y := prod.lift (pullback.fst g g) (pullback.snd g g)
    have hm : Mono m := by
      constructor
      intro W a b h
      apply pullback.hom_ext
      · simpa [m] using congrArg (· ≫ prod.fst) h
      · simpa [m] using congrArg (· ≫ prod.snd) h
    have hdm : (yoneda (C := Scheme.{u})).relativelyRepresentable.diagonal m :=
      Functor.relativelyRepresentable.of_isIso _ _
    have hcomp : pullback.diagonal g ≫ m = diag Y := by
      ext <;> simp [m]
    have hY' : (yoneda (C := Scheme.{u})).relativelyRepresentable
        (pullback.diagonal g ≫ m) := by
      rw [hcomp]; exact representableDiagonal_iff_diag.1 hY
    exact (yoneda (C := Scheme.{u})).relativelyRepresentable.of_postcomp _ m hdm hY'
  refine representableDiagonal_iff.2 fun T a ↦ ?_
  have hdfst : (yoneda (C := Scheme.{u})).relativelyRepresentable.diagonal
      (pullback.fst f g) :=
    (yoneda (C := Scheme.{u})).relativelyRepresentable.diagonal.pullback_fst f g hdg
  exact (yoneda (C := Scheme.{u})).relativelyRepresentable.of_postcomp a _ hdfst
    (hX.relativelyRepresentable (a ≫ pullback.fst f g))

end Stack

end HodgeAtoms
