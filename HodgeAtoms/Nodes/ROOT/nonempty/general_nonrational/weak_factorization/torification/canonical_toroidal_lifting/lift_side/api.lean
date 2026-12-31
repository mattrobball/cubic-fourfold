module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side

/-!
# The defining conditions of one side of the canonical toroidal lift
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- One side of a canonical toroidal lift is given by the conditions listed in its definition. -/
theorem isCanonicalToroidalLiftSide_iff
    (BR : BlowUpSequenceFunctor (ReducedEquidimensionalScheme ℂ))
    {W Wtor Y Z : Over 𝐒} {Q : Scheme}
    [IsIntegral Wtor.left] [IsSeparated Wtor.hom]
    [LocallyOfFiniteType Wtor.hom] [QuasiCompact Wtor.hom]
    [IsIntegral Z.left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (s : W.left ⟶ Q) (J : Q.IdealSheafData) (f : Wtor.left ⟶ W.left)
    (Utor : Wtor.left.Opens) (rho : Y ⟶ W) (r : Z ⟶ Y) (h : Z ⟶ Wtor) :
    IsCanonicalToroidalLiftSide BR s J f Utor rho r h ↔
    IsIntegral Y.left ∧ IsSeparated Y.hom ∧ LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
    ∃ (X : ReducedEquidimensionalScheme ℂ) (T : Triple ℂ)
      (hX : X.obj.left = W.left) (hY : Y.left = (BR X).last)
      (hTX : T.X.left = Y.left)
      (_hTI : T.I = ((J.comap s).comap rho.left).comap (eqToHom hTX))
      (hZ : Z.left = (Hironaka.Sequence.BP T).last),
      X.obj.hom = eqToHom hX ≫ W.hom ∧
      T.X.hom = eqToHom hTX ≫ Y.hom ∧
      IsEmpty T.E.ι ∧
      T.IsPrincipalizedBy (Hironaka.Sequence.BP T) ∧
      rho.left = eqToHom hY ≫ ((BR X).composite ≫ eqToHom hX) ∧
      r.left = eqToHom hZ ≫ ((Hironaka.Sequence.BP T).composite ≫ eqToHom hTX) ∧
      ((J.comap s).comap (r.left ≫ rho.left)).IsInvertible ∧
      h.left ≫ f = r.left ≫ rho.left ∧
      IsProper r.left ∧
      TauCeti.AlgebraicGeometry.IsModification h.left ∧
      Smooth Y.hom ∧ Smooth Z.hom ∧
      IsToroidalEmbedding Z (h.left ⁻¹ᵁ Utor) ∧
      IsToroidalMorphism (h.left ⁻¹ᵁ Utor) Utor h ∧
      (IsProper W.hom → IsProper Y.hom ∧ IsProper Z.hom) ∧
      ∀ U : W.left.Opens, Smooth (U.ι ≫ W.hom) → IsIso (rho.left ∣_ U) :=
  Iff.rfl

end HodgeAtoms
