module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.Double

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Good truncation recovers the arrow defining a two-term complex in degrees zero and one. -/
@[blueprint "good_truncation_two_term"]
theorem goodTruncationArrow_double
    {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]
    [HasKernels A] [HasCokernels A] {X Y : A} (d : X ⟶ Y) :
    Nonempty ((goodTruncationArrow A).obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide))
      ≅ Arrow.mk d) := by
  let h01 : (ComplexShape.up ℤ).Rel 0 1 := by decide
  let K := HomologicalComplex.double d h01
  have hLeft : K.d (-1) 0 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ d h01 (-1) 0 (by decide)
  have hRight : K.d 1 2 = 0 :=
    HomologicalComplex.double_d_eq_zero₁ d h01 1 2 (by decide)
  let : IsIso (cokernel.π (K.d (-1) 0)) := by
    rw [hLeft]
    infer_instance
  let : IsIso (kernel.ι (K.d 1 2)) := by
    rw [hRight]
    infer_instance
  let l := (asIso (cokernel.π (K.d (-1) 0))).symm ≪≫
    HomologicalComplex.doubleXIso₀ d h01
  let r := asIso (kernel.ι (K.d 1 2)) ≪≫ HomologicalComplex.doubleXIso₁ d h01 (by decide)
  change Nonempty ((goodTruncationArrow A).obj K ≅ Arrow.mk d)
  refine ⟨Arrow.isoMk l r ?_⟩
  apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
  change cokernel.π (K.d (-1) 0) ≫ l.hom ≫ d =
    cokernel.π (K.d (-1) 0) ≫
      (cokernel.desc (K.d (-1) 0) (kernel.lift (K.d 1 2) (K.d 0 1) _) _) ≫ r.hom
  simp only [l, r, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc, cokernel.π_desc_assoc, kernel.lift_ι_assoc]
  change _ = (HomologicalComplex.double d h01).d 0 1 ≫ _
  rw [HomologicalComplex.double_d d h01 (by decide)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
