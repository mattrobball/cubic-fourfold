module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

universe u v w

variable {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

/-- Global sections of sheaves of abelian groups form an additive functor whenever
sheafification and the global sections functor exist. -/
@[blueprint "HodgeAtoms.instAdditiveSheafAddCommGrpCatΓ_hodgeAtoms_1"]
instance instAdditiveSheafAddCommGrpCatΓ_hodgeAtomsGeneral_1 :
    (Sheaf.Γ J AddCommGrpCat.{w}).Additive := by
  have hSheafify : (presheafToSheaf J AddCommGrpCat.{w}).Additive :=
    (sheafificationAdjunction J AddCommGrpCat.{w}).left_adjoint_additive
  have hConstant : (constantSheaf J AddCommGrpCat.{w}).Additive := by
    change ((Functor.const Cᵒᵖ) ⋙ presheafToSheaf J AddCommGrpCat.{w}).Additive
    infer_instance
  exact (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive

end HodgeAtoms
