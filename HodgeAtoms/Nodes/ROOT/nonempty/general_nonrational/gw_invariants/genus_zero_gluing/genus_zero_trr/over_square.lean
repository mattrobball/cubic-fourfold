module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_square
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

public section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Fibre integration on ordinary rational cohomology commutes with base change
of a product projection of smooth integral projective schemes. -/
@[blueprint "HodgeAtoms.trrBetti_over_square"]
theorem trrBetti_over_square {L Y Z R P : Over (Spec (.of ℂ))} (d e f : ℕ)
    [AlgebraicGeometry.IsIntegral L.left] [SmoothOfRelativeDimension d L.hom] [IsProjective L.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension e Y.hom] [IsProjective Y.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [SmoothOfRelativeDimension f Z.hom] [IsProjective Z.hom]
    [AlgebraicGeometry.IsIntegral R.left] [SmoothOfRelativeDimension (e + f) R.hom] [IsProjective R.hom]
    [AlgebraicGeometry.IsIntegral P.left] [SmoothOfRelativeDimension (d + f) P.hom] [IsProjective P.hom]
    (a : L ⟶ Y) (b : R ⟶ Y) (t : R ⟶ Z) (l : P ⟶ L) (r : P ⟶ R)
    (hr : IsPullback b.left t.left Y.hom Z.hom)
    (hp : IsPullback l.left r.left a.left b.left) :
    let H := fun X => OrdinaryCohomologyRing (ComplexPoint X) ℚ
    let tr := fun (X : Over (Spec (.of ℂ))) (n : ℕ)
        [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension n X.hom]
        [IsProjective X.hom] (x : H X) =>
      ((TopCat.of (ComplexPoint X)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * n) (x (2 * n))).hom (rationalFundamentalClass n X)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show H X' →ₐ[ℚ] H X from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
    ∀ (u : H L) (v : H Y), (∀ y : H Y, tr Y e (v * y) = tr L d (u * pull a y)) →
      ∀ w : H R, tr P (d + f) (pull l u * pull r w) = tr R (e + f) (pull b v * w) := by
  intro H tr pull u v hu w
  let obj (X : Over (Spec (.of ℂ))) (n : ℕ) [SmoothOfRelativeDimension n X.hom]
      [IsProjective X.hom] : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨X, SmoothOfRelativeDimension.smooth n _, stacksIsProjective_of_isProjective X.hom⟩
  have dim (X : Over (Spec (.of ℂ))) (n : ℕ) [SmoothOfRelativeDimension n X.hom]
      [IsProjective X.hom] [AlgebraicGeometry.IsIntegral X.left] :
      IsNonemptyEquidimensional (obj X n) n :=
    ⟨inferInstanceAs (Nonempty X.left),
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n X.hom⟩
  let a' : obj L d ⟶ obj Y e := ObjectProperty.homMk a
  let b' : obj R (e + f) ⟶ obj Y e := ObjectProperty.homMk b
  let t' : obj R (e + f) ⟶ obj Z f := ObjectProperty.homMk t
  let l' : obj P (d + f) ⟶ obj L d := ObjectProperty.homMk l
  let r' : obj P (d + f) ⟶ obj R (e + f) := ObjectProperty.homMk r
  have h := trrBetti_square (dim L d) (dim Y e) (dim Z f) (dim R (e + f))
    (dim P (d + f)) a' b' t' l' r' hr hp u v
  have he := h (by intro y; rw [trrBetti_pull a']; exact hu y) w
  rw [trrBetti_pull l', trrBetti_pull r', trrBetti_pull b'] at he
  exact he

end HodgeAtoms
