module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- On a class represented by a morphism from the constant integer sheaf, the degree-zero
sheaf cohomology equivalence is evaluation of the adjunction image at `1`. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_degree_zero.equiv_zero_on_mk0"]
theorem equiv_zero_on_mk0 (X : TopCat.{u})
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) :
    Sheaf.H.equiv₀ F (T := (⊤ : Opens X)) Limits.isTerminalTop (Ext.mk₀ φ) =
      ConcreteCategory.hom
        ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          Limits.isTerminalTop).homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) F φ)
        (ULift.up 1) := by
  have h : Ext.homEquiv₀ (Ext.mk₀ φ) = φ := Equiv.symm_apply_apply _ φ
  have hadd : Ext.addEquiv₀ (Ext.mk₀ φ) = φ := h
  unfold Sheaf.H.equiv₀
  simp only [AddEquiv.trans_apply, hadd]
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
  rfl

end HodgeAtoms
