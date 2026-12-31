module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine universal property of the incidence subscheme `I` in terms of vanishing of the
four binary cubic coefficients. -/
abbrev IncidenceCoeffCondition (F : MvPolynomial (Fin 6) ℂ) (I : Inc.IdealSheafData) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (g : Spec (CommRingCat.of A) ⟶ Inc),
    g ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) x hx →
    g ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) y hy →
    ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
      ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y)
        ((MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
          (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
            Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F).coeff k) = 0)

end HodgeAtoms
