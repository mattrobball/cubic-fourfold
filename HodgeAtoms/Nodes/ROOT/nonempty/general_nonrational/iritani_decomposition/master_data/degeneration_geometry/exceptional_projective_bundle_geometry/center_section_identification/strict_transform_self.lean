module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- If the centre `D` restricts to an invertible ideal sheaf on the closed subscheme
cut out by `J`, then blowing up along `D` does not change that subscheme: its strict
transform is canonically isomorphic to the subscheme itself, over the ambient scheme. -/
@[blueprint "iritani_center_section_strict_transform_self"]
theorem HodgeAtoms.centerSectionStrictTransformSelf
    {X : Scheme.{0}} (D J : X.IdealSheafData)
    (hInv : (D.comap J.subschemeι).IsInvertible) :
    ∃ eT : (J.strictTransform D).subscheme ≅ J.subscheme,
      eT.hom ≫ J.subschemeι = (J.strictTransform D).subschemeι ≫ D.blowUpπ := by
  haveI : IsIso (D.comap J.subschemeι).blowUpπ :=
    Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible
      (D.comap J.subschemeι) hInv
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_iso_strictTransform_subscheme
    (D := D) (J := J) (π := D.blowUpπ) (π' := (D.comap J.subschemeι).blowUpπ)
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := D))
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := D.comap J.subschemeι))
  let eT : (J.strictTransform D).subscheme ≅ J.subscheme :=
    e.symm ≪≫ asIso (D.comap J.subschemeι).blowUpπ
  refine ⟨eT, ?_⟩
  change (e.inv ≫ (D.comap J.subschemeι).blowUpπ) ≫ J.subschemeι =
    (J.strictTransform D).subschemeι ≫ D.blowUpπ
  rw [Category.assoc, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl
