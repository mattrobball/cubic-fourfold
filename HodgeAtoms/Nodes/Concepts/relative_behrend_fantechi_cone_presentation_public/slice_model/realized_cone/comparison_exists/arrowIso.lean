module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false

universe u v w t

/-- For a two-term complex `δ : A ⟶ D` of abelian sheaves, the transported good truncation
arrow of its double complex is isomorphic to the arrow `δ` itself, with the two endpoint
identifications given by the canonical cokernel projection and kernel inclusion. -/
theorem exists_arrowIso_transportedGoodTruncationArrow_double
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D) :
    ∀ (z' z0' : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})),
      ∃ e : Arrow.mk δ ≅
          (@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ z' z0' _ _).obj
            (@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _ z' _ A D δ ℤ
              (ComplexShape.up ℤ) 0 1 (by decide)),
        HEq e.hom.left
          ((HomologicalComplex.doubleXIso₀ (f := δ) (by decide) :
              (@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _ z0' _ A D δ ℤ
                (ComplexShape.up ℤ) 0 1 (by decide)).X 0 ≅ A).inv ≫
            cokernel.π ((@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _ z0' _ A D δ ℤ
              (ComplexShape.up ℤ) 0 1 (by decide)).d (-1) 0)) ∧
        HEq e.inv.right
          (kernel.ι ((@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _ z0' _ A D δ ℤ
              (ComplexShape.up ℤ) 0 1 (by decide)).d 1 2) ≫
            (HomologicalComplex.doubleXIso₁ (f := δ) (by decide) (by decide) :
              (@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _ z0' _ A D δ ℤ
                (ComplexShape.up ℤ) 0 1 (by decide)).X 1 ≅ D).hom) := by
  intro z' z0'
  let Ab := Sheaf J AddCommGrpCat.{w}
  obtain rfl : z' = z0' := Subsingleton.elim _ _
  letI : HasZeroMorphisms Ab := z'
  let Kz : @HomologicalComplex ℤ Ab _ z' (ComplexShape.up ℤ) :=
    HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ (by decide)
  let hLeft : Kz.d (-1) 0 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (f := δ) (by decide) (-1) 0 (by decide)
  let hRight : Kz.d 1 2 = 0 :=
    HomologicalComplex.double_d_eq_zero₁ (f := δ) (by decide) 1 2 (by decide)
  letI : IsIso (cokernel.π (Kz.d (-1) 0)) := by rw [hLeft]; infer_instance
  letI : IsIso (kernel.ι (Kz.d 1 2)) := by rw [hRight]; infer_instance
  let l : cokernel (Kz.d (-1) 0) ≅ A :=
    (asIso (cokernel.π (Kz.d (-1) 0))).symm ≪≫
      (HomologicalComplex.doubleXIso₀ (f := δ) (by decide) : Kz.X 0 ≅ A)
  let r : kernel (Kz.d 1 2) ≅ D :=
    asIso (kernel.ι (Kz.d 1 2)) ≪≫
      (HomologicalComplex.doubleXIso₁ (f := δ) (by decide) (by decide) : Kz.X 1 ≅ D)
  have hcomm : l.hom ≫ δ = ((goodTruncationArrow Ab).obj Kz).hom ≫ r.hom := by
    apply (cancel_epi (cokernel.π (Kz.d (-1) 0))).1
    change cokernel.π (Kz.d (-1) 0) ≫ l.hom ≫ δ =
      cokernel.π (Kz.d (-1) 0) ≫
        (cokernel.desc (Kz.d (-1) 0) (kernel.lift (Kz.d 1 2) (Kz.d 0 1) _) _) ≫ r.hom
    simp only [l, r, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.hom_inv_id_assoc, cokernel.π_desc_assoc, kernel.lift_ι_assoc]
    change _ = (HomologicalComplex.double (f := δ) (by decide)).d 0 1 ≫ _
    rw [HomologicalComplex.double_d (f := δ) (by decide) (by decide)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let α : (goodTruncationArrow Ab).obj Kz ≅ Arrow.mk δ := Arrow.isoMk l r hcomm
  let e : Arrow.mk δ ≅ (@transportedGoodTruncationArrow Ab _ z' z' _ _).obj Kz := α.symm
  refine ⟨e, ?_, ?_⟩
  · refine heq_of_eq ?_
    dsimp only [e]
    change α.inv.left = _
    have h1 : α.inv.left = l.inv :=
      Arrow.isoMk_inv_left (f := (goodTruncationArrow Ab).obj Kz) (g := Arrow.mk δ)
        l r hcomm
    have h2 : l.inv = (HomologicalComplex.doubleXIso₀ (f := δ) (by decide) :
        Kz.X 0 ≅ A).inv ≫ cokernel.π (Kz.d (-1) 0) := by
      dsimp only [l]
      rw [Iso.trans_inv, Iso.symm_inv, asIso_hom]
    exact h1.trans h2
  · refine heq_of_eq ?_
    dsimp only [e]
    change α.hom.right = _
    have h1 : α.hom.right = r.hom :=
      Arrow.isoMk_hom_right (f := (goodTruncationArrow Ab).obj Kz) (g := Arrow.mk δ)
        l r hcomm
    have h2 : r.hom = kernel.ι (Kz.d 1 2) ≫
        (HomologicalComplex.doubleXIso₁ (f := δ) (by decide) (by decide) :
          Kz.X 1 ≅ D).hom := by
      dsimp only [r]
      rw [Iso.trans_hom, asIso_hom]
    exact h1.trans h2

end HodgeAtoms.Stack
