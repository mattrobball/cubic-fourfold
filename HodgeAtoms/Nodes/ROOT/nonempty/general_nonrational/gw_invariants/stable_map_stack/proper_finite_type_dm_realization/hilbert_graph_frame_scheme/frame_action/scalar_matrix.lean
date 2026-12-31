module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.GeneralLinear

namespace HodgeAtoms.Stack

/-- The matrix of the image of a point of a diagonalizable group scheme under the scalar
representation of a character is a scalar matrix with an invertible entry. -/
theorem diagonalGroupSchemeHom_scalar_matrix (R : Type u) [CommRing R] (G : FGCommGrpCat.{u})
    (χ : G) (r : ℕ) (T : Over (Spec (CommRingCat.of R)))
    (s : T ⟶ (DiagonalizableGroup.groupScheme R G).X) :
    ∃ x : (Γ(T.left, ⊤))ˣ, ∀ i j : Fin r,
      ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
        ((s ≫ (DiagonalizableGroup.diagonalGroupSchemeHom G (Pi.basisFun R (Fin r))
          (fun _ => χ)).hom.hom).left ≫ eqToHom (groupScheme_X_left R r)).appTop)
            (genericMatrix R r i j) = if i = j then (x : Γ(T.left, ⊤)) else 0 := by
  let φ := DiagonalizableGroup.diagonalCoordinateMap (R := R) (Pi.basisFun R (Fin r))
    (fun _ : Fin r => χ)
  let θ : CommRingCat.of (MonoidAlgebra R G) ⟶ Γ(T.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (MonoidAlgebra R G))).inv ≫
      (s.left ≫ eqToHom (DiagonalizableGroup.groupScheme_X_left R G)).appTop
  have hleft : (DiagonalizableGroup.diagonalGroupSchemeHom G (Pi.basisFun R (Fin r))
        (fun _ => χ)).hom.hom.left ≫ eqToHom (groupScheme_X_left R r) =
      eqToHom (DiagonalizableGroup.groupScheme_X_left R G) ≫
        Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom) := by
    rw [DiagonalizableGroup.diagonalGroupSchemeHom_def]
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left,
      DiagonalizableGroup.eqToHom_hom_hom_left, Category.assoc, eqToHom_trans]
    rfl
  have hθ : (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
        ((s ≫ (DiagonalizableGroup.diagonalGroupSchemeHom G (Pi.basisFun R (Fin r))
          (fun _ => χ)).hom.hom).left ≫ eqToHom (groupScheme_X_left R r)).appTop =
      CommRingCat.ofHom φ.toAlgHom.toRingHom ≫ θ := by
    rw [Over.comp_left, Category.assoc, hleft, ← Category.assoc, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hu : IsUnit (MonoidAlgebra.single χ (1 : R)) :=
    ⟨⟨MonoidAlgebra.single χ 1, MonoidAlgebra.single χ⁻¹ 1, by
      rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]; rfl, by
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]; rfl⟩, rfl⟩
  have hu' : IsUnit (θ.hom (MonoidAlgebra.single χ (1 : R))) := hu.map θ.hom
  refine ⟨hu'.unit, fun i j => ?_⟩
  rw [hθ, IsUnit.unit_spec]
  change θ.hom (φ (genericMatrix R r i j)) = _
  have h1 : φ (genericMatrix R r i j) =
      Matrix.diagonal (fun _ : Fin r => MonoidAlgebra.single χ (1 : R)) i j :=
    (congrArg φ (genericMatrix_apply R r i j)).trans <|
      DiagonalizableGroup.diagonalCoordinateMap_X (Pi.basisFun R (Fin r)) (fun _ => χ) i j
  rw [h1, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero θ.hom

end HodgeAtoms.Stack
