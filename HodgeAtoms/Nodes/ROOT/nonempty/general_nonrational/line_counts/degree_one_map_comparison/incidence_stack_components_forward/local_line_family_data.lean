module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Extracted normalized line data on an incidence patch: the normalized basis vectors, the
joining line in `P5`, and its lift to `V`, with the line and base-change properties. -/
structure LocalLineFamilyData
    (X : Scheme.{0})
    (iP5 : X ⟶ incidenceP5)
    (A : Type) [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A) (i j : Fin 6) (d : Aˣ) where
  hx : Ideal.span (Set.range x) = ⊤
  hy : Ideal.span (Set.range y) = ⊤
  hxi : x i = 1
  hd : (d : A) = y j - x j * y i
  a : Fin 6 → A
  b : Fin 6 → A
  hai : a i = 1
  haj : a j = 0
  hbi : b i = 0
  hbj : b j = 1
  x_rel : ∀ k, x k = a k + x j * b k
  y_rel : ∀ k, y k = y i * a k + y j * b k
  l : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ incidenceP5
  hl : ∀ (C : Type) [CommRing C] [Algebra A C] [Algebra ℂ C]
      [IsScalarTower ℂ A C]
      (v : Fin 2 → C) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A C (a k) + v 1 * algebraMap A C (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A C (a k) + v 1 * algebraMap A C (b k)) hw
  lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ X
  hlV_base : lV ≫ (iP5 ≫ incidenceToBaseP5) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  hlV_iP5 : lV ≫ iP5 = l

end HodgeAtoms
