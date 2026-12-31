module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- The forward form of step 1 of assessment 263 for `dec_hodge_quotient`, with no
bases or Hodge data: the `hopfSpec` conjugation automorphism of `GL_n` over
`Spec ℚ` built from a rational invertible matrix `P` via the opposite (not
symmetric opposite) coordinate conjugation iso sends the matrix of every
`A`-point to its conjugate by the image of `P` in `A`. This is the form a
corrected `dec_hodge_quotient` ambient iso needs. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_conj_points_forward"]
theorem dec_hodge_quotient_conj_points_forward
    (n : ℕ) (P : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (A : Type) [CommRing A] [Algebra ℚ A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℚ n).X) :
    TauCeti.GeneralLinear.schemePointsMulEquiv n A
        (p ≫ (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n) ≪≫
          (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).mapIso
            (TauCeti.GeneralLinear.conjCoordinateIso P).op ≪≫
          (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n)).symm).hom.hom.hom) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ A) P *
        TauCeti.GeneralLinear.schemePointsMulEquiv n A p *
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ A) P)⁻¹ := by
  classical
  obtain ⟨q, rfl⟩ := (TauCeti.GeneralLinear.groupSchemePointMulEquiv n A).surjective p
  set φ : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n ≅
      TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n :=
    TauCeti.GeneralLinear.conjCoordinateIso P with hφdef
  set conjIso : TauCeti.GeneralLinear.groupScheme ℚ n ≅
      TauCeti.GeneralLinear.groupScheme ℚ n :=
    eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n) ≪≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).mapIso φ.op ≪≫
      (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n)).symm with hconjdef
  have hcoord : (φ.op).hom = φ.hom.op := by simp
  have hhom : conjIso.hom =
      eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map φ.hom.op ≫
        eqToHom (TauCeti.GeneralLinear.groupScheme_def ℚ n).symm := by
    simp only [hconjdef, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      eqToIso.hom, eqToIso.inv, hcoord]
  have hmid_gen : ∀ {G' : Grp (Over (Spec (CommRingCat.of ℚ)))}
      (hG' : G' = (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj
        (Opposite.op (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)))
      (ψ : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n ⟶
        TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n),
      (eqToHom hG' ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map ψ.op ≫
          eqToHom hG'.symm).hom.hom.left =
        eqToHom (congrArg (fun K : Grp (Over (Spec (CommRingCat.of ℚ))) ↦ K.X.left) hG') ≫
          Spec.map (CommRingCat.ofHom
            (ψ.hom.toAlgHom :
              TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →+*
                TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) ≫
          eqToHom (congrArg (fun K : Grp (Over (Spec (CommRingCat.of ℚ))) ↦ K.X.left) hG').symm := by
    intro G' hG' ψ
    subst G'
    rw [← AlgHom.toRingHom_eq_coe]
    rfl
  have hmid : (conjIso.hom.hom.hom).left =
      eqToHom (congrArg
          (fun K : Grp (Over (Spec (CommRingCat.of ℚ))) ↦ K.X.left)
          (TauCeti.GeneralLinear.groupScheme_def ℚ n)) ≫
        Spec.map (CommRingCat.ofHom
          (φ.hom.hom.toAlgHom :
            TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →+*
              TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) ≫
        eqToHom (congrArg
          (fun K : Grp (Over (Spec (CommRingCat.of ℚ))) ↦ K.X.left)
          (TauCeti.GeneralLinear.groupScheme_def ℚ n)).symm := by
    rw [hhom]
    exact hmid_gen (TauCeti.GeneralLinear.groupScheme_def ℚ n) φ.hom
  have hGX : (TauCeti.GeneralLinear.groupScheme ℚ n).X.left =
      Spec (CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :=
    congrArg (fun K : Grp (Over (Spec (CommRingCat.of ℚ))) ↦ K.X.left)
      (TauCeti.GeneralLinear.groupScheme_def ℚ n)
  have hpoint : TauCeti.GeneralLinear.groupSchemePointMulEquiv n A q ≫
        conjIso.hom.hom.hom =
      TauCeti.GeneralLinear.groupSchemePointMulEquiv n A
        (WithConv.toConv (q.ofConv.comp φ.hom.hom.toAlgHom)) := by
    apply Over.OverMorphism.ext
    erw [Over.comp_left,
      TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left, hmid,
      TauCeti.GeneralLinear.groupSchemePointMulEquiv_apply_left]
    change (Spec.map (CommRingCat.ofHom (q.ofConv : _ →+* A)) ≫ eqToHom hGX.symm) ≫
        eqToHom hGX ≫
        Spec.map (CommRingCat.ofHom
          (φ.hom.hom.toAlgHom :
            TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →+*
              TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) ≫
        eqToHom hGX.symm =
      Spec.map (CommRingCat.ofHom
          ((q.ofConv.comp φ.hom.hom.toAlgHom) :
            TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →+* A)) ≫
        eqToHom hGX.symm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hpoint, TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv,
    TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
  exact TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_conjCoordinateIso P A q

end HodgeAtoms

end
