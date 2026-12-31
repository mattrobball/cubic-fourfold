module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On the spectrum of a commutative Hopf algebra, the coordinate map of multiplication is comultiplication under the tensor comparison for the spectrum functor. -/
theorem frameHopfSpecMultiplication {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R) :
    let _br : (algSpec (CommRingCat.of R)).Braided := braidedAlgSpec
    let B := op (CommAlgCat.of R H)
    let F := algSpec (CommRingCat.of R)
    let G := (hopfSpec (CommRingCat.of R)).obj (op H)
    F.map (CommAlgCat.ofHom (Bialgebra.comulAlgHom R H)).op =
      Functor.OplaxMonoidal.δ (algSpec (CommRingCat.of R)) B B ≫ μ[G.X] := by
  intro br B F G
  have h : μ[G.X] = Functor.LaxMonoidal.μ (algSpec (CommRingCat.of R)) B B ≫
      F.map (CommAlgCat.ofHom (Bialgebra.comulAlgHom R H)).op := by
    exact (algSpec (CommRingCat.of R)).mapGrp_obj_grp_mul
      ((commHopfAlgCatEquivCogrpCommAlgCat (CommRingCat.of R)).functor.leftOp.obj (op H))
  rw [h, Functor.Monoidal.δ_μ_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- An affine group scheme over an affine base has a Hopf presentation whose coordinate comultiplication corresponds to the transported group multiplication. -/
theorem frameHopfPresentation {R : Type u} [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom G.X.hom] :
    let _br : (algSpec (CommRingCat.of R)).Braided := braidedAlgSpec
    ∃ (H : CommHopfAlgCat.{u} R)
      (e : G.X ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H))),
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (Bialgebra.comulAlgHom R H)).op =
        Functor.OplaxMonoidal.δ (algSpec (CommRingCat.of R))
          (op (CommAlgCat.of R H)) (op (CommAlgCat.of R H)) ≫
          (e.inv ⊗ₘ e.inv) ≫ μ[G.X] ≫ e.hom := by
  intro br
  obtain ⟨W,⟨i⟩⟩ := (essImage_hopfSpec (G := G)).mpr (isAffine_of_isAffineHom G.X.hom)
  let e : G.X ≅ ((hopfSpec (CommRingCat.of R)).obj W).X := (Grp.forget _).mapIso i.symm
  refine ⟨W.unop, e, ?_⟩
  refine (frameHopfSpecMultiplication W.unop).trans ?_
  have h : (e.inv ⊗ₘ e.inv) ≫ μ[G.X] ≫ e.hom =
      μ[((hopfSpec (CommRingCat.of R)).obj W).X] := by
    have hm : (e.inv ⊗ₘ e.inv) ≫ μ[G.X] =
        μ[((hopfSpec (CommRingCat.of R)).obj W).X] ≫ e.inv :=
      (IsMonHom.mul_hom i.hom.hom.hom).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.inv_hom_id).trans
        (Category.comp_id _))))
  exact congrArg (Functor.OplaxMonoidal.δ (algSpec (CommRingCat.of R))
    (op (CommAlgCat.of R W.unop)) (op (CommAlgCat.of R W.unop)) ≫ ·) h.symm

end HodgeAtoms
