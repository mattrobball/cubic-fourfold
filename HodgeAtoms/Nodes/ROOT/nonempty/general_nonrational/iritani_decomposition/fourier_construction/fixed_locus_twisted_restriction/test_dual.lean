module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_cone_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pull
import StacksFrontier.Algebra.Homology.InternalHomComplex
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The duals of complementary injections give a product diagram on the small étale site. -/
theorem bigJFixed_test_dual
    {X : StackInGroupoids.{0}} {A B C : DifferentialStackModules X}
    (i : A ⟶ C) (j : B ⟶ C) (h : IsIso (biprod.desc i j)) :
    let u := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))
    IsIso (biprod.lift ((MonoidalClosed.pre i).app u) ((MonoidalClosed.pre j).app u)) := by
  intro u
  haveI := h
  have hpre_add : ∀ {P Q : DifferentialStackModules X} (f g : P ⟶ Q)
      (W : DifferentialStackModules X),
      (MonoidalClosed.pre (f + g)).app W =
        (MonoidalClosed.pre f).app W + (MonoidalClosed.pre g).app W := by
    intro P Q f g W
    apply MonoidalClosed.uncurry_injective
    simp only [Stacks.CategoryTheory.MonoidalClosed.uncurry_add,
      MonoidalClosed.uncurry_pre, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]
  let r := inv (biprod.desc i j) ≫ biprod.fst
  let s := inv (biprod.desc i j) ≫ biprod.snd
  have hir : i ≫ r = 𝟙 A := by
    unfold r
    conv_lhs => lhs; rw [← biprod.inl_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  have his : i ≫ s = 0 := by
    unfold s
    conv_lhs => lhs; rw [← biprod.inl_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_snd]
  have hjr : j ≫ r = 0 := by
    unfold r
    conv_lhs => lhs; rw [← biprod.inr_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_fst]
  have hjs : j ≫ s = 𝟙 B := by
    unfold s
    conv_lhs => lhs; rw [← biprod.inr_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_snd]
  have hsum : r ≫ i + s ≫ j = 𝟙 C := by
    apply (cancel_epi (biprod.desc i j)).mp
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add, reassoc_of% hir, reassoc_of% his,
      reassoc_of% hjr, reassoc_of% hjs]
  have hri : (MonoidalClosed.pre r).app u ≫ (MonoidalClosed.pre i).app u = 𝟙 _ := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, hir]
    simp
  have hrj : (MonoidalClosed.pre r).app u ≫ (MonoidalClosed.pre j).app u = 0 := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, hjr]
    exact Stacks.CategoryTheory.MonoidalClosed.pre_app_zero u
  have hsj : (MonoidalClosed.pre s).app u ≫ (MonoidalClosed.pre j).app u = 𝟙 _ := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, hjs]
    simp
  have hsi : (MonoidalClosed.pre s).app u ≫ (MonoidalClosed.pre i).app u = 0 := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, his]
    exact Stacks.CategoryTheory.MonoidalClosed.pre_app_zero u
  have hcomp₁ : biprod.lift ((MonoidalClosed.pre i).app u) ((MonoidalClosed.pre j).app u) ≫
      biprod.desc ((MonoidalClosed.pre r).app u) ((MonoidalClosed.pre s).app u) = 𝟙 _ := by
    rw [biprod.lift_desc, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp,
      Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, ← hpre_add, hsum]
    simp
  have c₁ : biprod.inl ≫ (biprod.desc ((MonoidalClosed.pre r).app u)
      ((MonoidalClosed.pre s).app u) ≫ biprod.lift ((MonoidalClosed.pre i).app u)
      ((MonoidalClosed.pre j).app u)) = biprod.inl := by
    rw [← Category.assoc, biprod.inl_desc]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, hri, biprod.inl_fst]
    · rw [Category.assoc, biprod.lift_snd, hrj, biprod.inl_snd]
  have c₂ : biprod.inr ≫ (biprod.desc ((MonoidalClosed.pre r).app u)
      ((MonoidalClosed.pre s).app u) ≫ biprod.lift ((MonoidalClosed.pre i).app u)
      ((MonoidalClosed.pre j).app u)) = biprod.inr := by
    rw [← Category.assoc, biprod.inr_desc]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, hsi, biprod.inr_fst]
    · rw [Category.assoc, biprod.lift_snd, hsj, biprod.inr_snd]
  have hcomp₂ : biprod.desc ((MonoidalClosed.pre r).app u) ((MonoidalClosed.pre s).app u) ≫
      biprod.lift ((MonoidalClosed.pre i).app u) ((MonoidalClosed.pre j).app u) = 𝟙 _ := by
    apply biprod.hom_ext'
    · rw [Category.comp_id]; exact c₁
    · rw [Category.comp_id]; exact c₂
  exact ⟨⟨biprod.desc ((MonoidalClosed.pre r).app u) ((MonoidalClosed.pre s).app u),
    hcomp₁, hcomp₂⟩⟩

end HodgeAtoms
