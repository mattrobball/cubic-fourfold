module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {W : StackInGroupoids.{0}} {B : StackInGroupoids.{0}}
  {f : StackInGroupoids.Hom W B} {hW : IsDeligneMumford W} {hB : IsAlgebraicStack B}
  {E E' : RelativePerfectObstructionTheory f hW hB} {P : DifferentialStackModules W}
  (β : E'.resolution ≅
    E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)

/-- The first-component form of the compatibility of the biproduct term identification with the
differentials and the isomorphism `β`. -/
theorem inl_inv_comp_d :
    biprod.inl ≫
        (asIso (β.hom.f (-1)) ≪≫
          (HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod
            E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) ≪≫
          biprod.mapIso (Iso.refl _) (Iso.refl _)).inv ≫
        E'.resolution.d (-1) 0 =
      E.resolution.d (-1) 0 ≫ biprod.inl ≫
        ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod
          E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
        β.inv.f 0 := by
  have hinvβ : ∀ n : ℤ, inv (β.hom.f n) = β.inv.f n := by
    intro n
    apply IsIso.inv_eq_of_hom_inv_id
    have h := congrArg (fun φ => φ.f n) β.hom_inv_id
    simpa [HomologicalComplex.comp_f] using h
  have KEY2 : ((HomologicalComplex.eval _ _ (-1)).mapBiprod _ _).hom ≫
        biprod.map (E.resolution.d (-1) 0)
          (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) =
      (E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
          (-1) 0 ≫
        ((HomologicalComplex.eval _ _ 0).mapBiprod _ _).hom := by
    have hSd : ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
        (-1) 0 = 0 :=
      (isZero_zero _).eq_zero_of_tgt _
    apply biprod.hom_ext
    · simp [Functor.mapBiprod, HomologicalComplex.Hom.comm]
    · have hcomm := (HomologicalComplex.Hom.comm (biprod.snd : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P ⟶
        (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) (-1) 0).symm
      simp [Functor.mapBiprod, HomologicalComplex.Hom.comm, hSd, hcomm]
  have KEY2inv : ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
        (E.resolution ⊞
          (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0 =
      biprod.map (E.resolution.d (-1) 0)
        (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) ≫
        ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv := by
    have KEY2' : ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).hom ≫
          biprod.map (E.resolution.d (-1) 0)
            (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) =
        (E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
            (-1) 0 ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).hom := KEY2
    simp only [Iso.eq_comp_inv, Category.assoc, ← KEY2']
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] <;> rfl
  calc biprod.inl ≫
        (asIso (β.hom.f (-1)) ≪≫
          (HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod
            E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) ≪≫
          biprod.mapIso (Iso.refl _) (Iso.refl _)).inv ≫
        E'.resolution.d (-1) 0
      = biprod.inl ≫ ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
          inv (β.hom.f (-1)) ≫ E'.resolution.d (-1) 0 := by
        simp only [← Category.assoc, Iso.trans_inv, asIso_inv, biprod.mapIso_inv, Iso.refl_inv,
          biprod.inl_map, Category.id_comp]
    _ = biprod.inl ≫ ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
          (E.resolution ⊞
            (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
            (-1) 0 ≫ β.inv.f 0 := by
        rw [hinvβ]
        congr 1
        rw [HomologicalComplex.Hom.comm β.inv (-1) 0]
    _ = biprod.inl ≫ (biprod.map (E.resolution.d (-1) 0)
          (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫ β.inv.f 0) := by
        have h := congrArg (fun φ => biprod.inl ≫ φ ≫ β.inv.f 0) KEY2inv
        simp only [Category.assoc] at h; exact h
    _ = E.resolution.d (-1) 0 ≫ biprod.inl ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫ β.inv.f 0 := by
        rw [← Category.assoc, biprod.inl_map, Category.assoc] <;> rfl

/-- The second-component form of the compatibility of the biproduct term identification with the
differentials and the isomorphism `β`. -/
theorem inr_inv_comp_d :
    biprod.inr ≫
        (asIso (β.hom.f (-1)) ≪≫
          (HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod
            E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) ≪≫
          biprod.mapIso (Iso.refl _) (Iso.refl _)).inv ≫
        E'.resolution.d (-1) 0 =
      ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0 ≫
        biprod.inr ≫
        ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod
          E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
        β.inv.f 0 := by
  have hinvβ : ∀ n : ℤ, inv (β.hom.f n) = β.inv.f n := by
    intro n
    apply IsIso.inv_eq_of_hom_inv_id
    have h := congrArg (fun φ => φ.f n) β.hom_inv_id
    simpa [HomologicalComplex.comp_f] using h
  have KEY2 : ((HomologicalComplex.eval _ _ (-1)).mapBiprod _ _).hom ≫
        biprod.map (E.resolution.d (-1) 0)
          (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) =
      (E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
          (-1) 0 ≫
        ((HomologicalComplex.eval _ _ 0).mapBiprod _ _).hom := by
    have hSd : ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
        (-1) 0 = 0 :=
      (isZero_zero _).eq_zero_of_tgt _
    apply biprod.hom_ext
    · simp [Functor.mapBiprod, HomologicalComplex.Hom.comm]
    · have hcomm := (HomologicalComplex.Hom.comm (biprod.snd : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P ⟶
        (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) (-1) 0).symm
      simp [Functor.mapBiprod, HomologicalComplex.Hom.comm, hSd, hcomm]
  have KEY2inv : ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
        (E.resolution ⊞
          (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0 =
      biprod.map (E.resolution.d (-1) 0)
        (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) ≫
        ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv := by
    have KEY2' : ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).hom ≫
          biprod.map (E.resolution.d (-1) 0)
            (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) =
        (E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
            (-1) 0 ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).hom := KEY2
    simp only [Iso.eq_comp_inv, Category.assoc, ← KEY2']
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] <;> rfl
  calc biprod.inr ≫
        (asIso (β.hom.f (-1)) ≪≫
          (HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod
            E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P) ≪≫
          biprod.mapIso (Iso.refl _) (Iso.refl _)).inv ≫
        E'.resolution.d (-1) 0
      = biprod.inr ≫ ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
          inv (β.hom.f (-1)) ≫ E'.resolution.d (-1) 0 := by
        simp only [← Category.assoc, Iso.trans_inv, asIso_inv, biprod.mapIso_inv, Iso.refl_inv,
          biprod.inr_map, Category.id_comp]
    _ = biprod.inr ≫ ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫
          (E.resolution ⊞
            (CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d
            (-1) 0 ≫ β.inv.f 0 := by
        rw [hinvβ]
        congr 1
        rw [HomologicalComplex.Hom.comm β.inv (-1) 0]
    _ = biprod.inr ≫ (biprod.map (E.resolution.d (-1) 0)
          (((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0) ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫ β.inv.f 0) := by
        have h := congrArg (fun φ => biprod.inr ≫ φ ≫ β.inv.f 0) KEY2inv
        simp only [Category.assoc] at h; exact h
    _ = ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P).d (-1) 0 ≫
          biprod.inr ≫
          ((HomologicalComplex.eval (DifferentialStackModules W) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W) (-1)).obj P)).inv ≫ β.inv.f 0 := by
        rw [← Category.assoc, biprod.inr_map, Category.assoc] <;> rfl

end HodgeAtoms
