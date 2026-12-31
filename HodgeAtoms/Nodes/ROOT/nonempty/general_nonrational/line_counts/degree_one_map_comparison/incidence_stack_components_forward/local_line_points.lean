module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_family_data

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The point formula for `lV` obtained from the point formula for its composite with `iP5`. -/
theorem LocalLineFamilyData.hlV_pt
    {X : Scheme.{0}}
    {iP5 : X ⟶ incidenceP5}
    {A : Type} [CommRing A] [Algebra ℂ A]
    {x y : Fin 6 → A} {i j : Fin 6} {d : Aˣ}
    (D : LocalLineFamilyData X iP5 A x y i j d) :
    ∀ (C : Type) [CommRing C] [Algebra A C] [Algebra ℂ C]
      [IsScalarTower ℂ A C]
      (v : Fin 2 → C) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A C (D.a k) + v 1 * algebraMap A C (D.b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ D.lV ≫ iP5 =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A C (D.a k) +
            v 1 * algebraMap A C (D.b k)) hw := by
  intro C _ _ _ _ v hv hw
  rw [D.hlV_iP5]
  exact D.hl C v hv hw

end HodgeAtoms
