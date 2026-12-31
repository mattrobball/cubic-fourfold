module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe w

/-- Extend a fibrewise self-equivalence of the slice pseudofunctor, with
a comparison along the specified slice inclusion. -/
theorem exists_equivalence_of_sliceInclusion
    {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, w, 1} F i)
    (hg : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension F).obj ⟨T⟩))
    (r : F ⟶ F) (hr : ∀ a, (r.app a).toFunctor.IsEquivalence) :
    ∃ R : sliceExtension F ⟶ sliceExtension F, (∀ a, (R.app a).toFunctor.IsEquivalence) ∧
      Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft R ≅ r ≫ i) := by
  let P := (Over.forget S).op.toPseudofunctor
  haveI := hr
  obtain ⟨s, ⟨rs⟩, ⟨sr⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence r
  obtain ⟨R, ⟨hR⟩⟩ := exists_extension_of_sliceInclusion hg hi (r ≫ i)
  obtain ⟨L, ⟨hL⟩⟩ := exists_extension_of_sliceInclusion hg hi (s ≫ i)
  have comp (a b : F ⟶ F) (A B : sliceExtension F ⟶ sliceExtension F)
      (ea : i ≫ P.whiskerLeft A ≅ a ≫ i)
      (eb : i ≫ P.whiskerLeft B ≅ b ≫ i)
      (e : a ≫ b ≅ 𝟙 F) : A ≫ B ≅ 𝟙 (sliceExtension F) := by
    apply strongTransIsoOfSliceRestriction hi
    exact whiskerLeftIso i (P.whiskerLeftComp A B) ≪≫
      (α_ i (P.whiskerLeft A) (P.whiskerLeft B)).symm ≪≫
      whiskerRightIso ea (P.whiskerLeft B) ≪≫ (α_ a i (P.whiskerLeft B)) ≪≫
      whiskerLeftIso a eb ≪≫ (α_ a b i).symm ≪≫ whiskerRightIso e i ≪≫
      (λ_ i) ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (P.whiskerLeftId _).symm
  refine ⟨R, ?_, ⟨hR⟩⟩
  intro a
  let e :=
    CategoryTheory.Equivalence.mk (R.app a).toFunctor (L.app a).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (comp r s R L hR hL rs).symm a))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (comp s r L R hL hR sr) a))
  exact CategoryTheory.Equivalence.isEquivalence_functor e

end HodgeAtoms.Stack
