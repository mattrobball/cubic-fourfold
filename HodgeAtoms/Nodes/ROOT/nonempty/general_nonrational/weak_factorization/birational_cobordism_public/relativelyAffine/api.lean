module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Constructor form of `relativelyAffine`: the defining existential data
(an invariant affine morphism whose invariant-function comparison is an
isomorphism) gives relative affineness. -/
theorem relativelyAffine_of_exists {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W : Scheme.{u}} (w : W ⟶ S) [ModObj G (Over.mk w)]
    (h : ∃ (Q : Scheme.{u}) (q : Q ⟶ S) (π : Over.mk w ⟶ Over.mk q),
      ∃ invariant : γ[G, Over.mk w] ≫ π =
          CartesianMonoidalCategory.snd G (Over.mk w) ≫ π,
        IsAffineHom π.left ∧
        IsIso (invariantFunctions w q _ π invariant).2.1) :
    relativelyAffine (G := G) w :=
  h

/-- An action is relatively affine if and only if there is an invariant affine morphism whose
invariant-function comparison is an isomorphism. -/
theorem relativelyAffine_iff {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W : Scheme.{u}} (w : W ⟶ S) [ModObj G (Over.mk w)] :
    relativelyAffine (G := G) w ↔ ∃ (Q : Scheme.{u}) (q : Q ⟶ S) (π : Over.mk w ⟶ Over.mk q),
      ∃ invariant : γ[G, Over.mk w] ≫ π =
          CartesianMonoidalCategory.snd G (Over.mk w) ≫ π,
        IsAffineHom π.left ∧
        IsIso (invariantFunctions w q _ π invariant).2.1 :=
  Iff.rfl

end HodgeAtoms
