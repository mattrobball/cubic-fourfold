module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_gl

public noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GeneralLinear
open scoped MonObj

namespace HodgeAtoms.Stack

/-- The matrix of the `T`-point `g` of the general linear group scheme. -/
local notation3 "glMat[" R ", " r ", " g "]" =>
  fun (i j : ULift (Fin r)) =>
    ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
      (Over.Hom.left g ≫ eqToHom (groupScheme_X_left R r)).appTop)
        (genericMatrix R r (ULift.down i) (ULift.down j))

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The unit of the general linear group acts on the free module as the identity. -/
theorem freeMatrixHom_glPoint_one (T : Over (Spec (CommRingCat.of R))) :
    (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left)
      glMat[R, r, (1 : T ⟶ (groupScheme R r).X)]).hom = 𝟙 _ := by
  obtain ⟨hmul, -, hsimp⟩ := glPoint_freeMatrixHom_action R r
  obtain ⟨e, he, hu⟩ := hsimp T (Iso.refl _)
  have h2 : e * e = e := hu _ ((hmul T e e).trans (by rw [he]; exact Category.id_comp _))
  rw [← mul_eq_left.mp h2]
  exact he

/-- The matrices of a point of the general linear group and of its inverse are inverse. -/
theorem freeMatrixHom_glPoint_mul_inv {T : Over (Spec (CommRingCat.of R))}
    (g h : T ⟶ (groupScheme R r).X) (hg : h * g = 1) :
    (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, h]).hom = 𝟙 _ := by
  rw [← (glPoint_freeMatrixHom_action R r).1 T h g, hg]
  exact freeMatrixHom_glPoint_one R r T

/-- The automorphism of the free module of rank `r` on `T` given by a `T`-point of the general
linear group. -/
def glPointAut {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ (groupScheme R r).X) :
    SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) where
  hom := (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom
  inv := (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g⁻¹]).hom
  hom_inv_id := freeMatrixHom_glPoint_mul_inv R r g g⁻¹ (inv_mul_cancel g)
  inv_hom_id := freeMatrixHom_glPoint_mul_inv R r g⁻¹ g (mul_inv_cancel g)

/-- The automorphism of a point is the one with the matrix of the point. -/
theorem glPointAut_hom {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ (groupScheme R r).X) :
    (glPointAut R r g).hom =
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom := (rfl)

/-- The unit acts as the identity. -/
theorem glPointAut_one (T : Over (Spec (CommRingCat.of R))) :
    glPointAut R r (1 : T ⟶ (groupScheme R r).X) = Iso.refl _ :=
  Iso.ext (freeMatrixHom_glPoint_one R r T)

/-- A product acts by the second factor followed by the first. -/
theorem glPointAut_mul {T : Over (Spec (CommRingCat.of R))} (g h : T ⟶ (groupScheme R r).X) :
    glPointAut R r (g * h) = glPointAut R r h ≪≫ glPointAut R r g :=
  Iso.ext ((glPoint_freeMatrixHom_action R r).1 T g h)

/-- The automorphisms of points are compatible with pullback. -/
theorem glPointAut_pullback {T T' : Over (Spec (CommRingCat.of R))} (a : T' ⟶ T)
    (g : T ⟶ (groupScheme R r).X) :
    (Scheme.Modules.pullback a.left).map (glPointAut R r g).hom ≫
        (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom =
      (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom ≫
        (glPointAut R r (a ≫ g)).hom :=
  (glPoint_freeMatrixHom_action R r).2.1 T T' a g

/-- Every automorphism of the free module comes from exactly one point. -/
theorem glPointAut_existsUnique {T : Over (Spec (CommRingCat.of R))}
    (α : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r))) :
    ∃! g : T ⟶ (groupScheme R r).X, (glPointAut R r g).hom = α.hom :=
  (glPoint_freeMatrixHom_action R r).2.2 T α

end HodgeAtoms.Stack
