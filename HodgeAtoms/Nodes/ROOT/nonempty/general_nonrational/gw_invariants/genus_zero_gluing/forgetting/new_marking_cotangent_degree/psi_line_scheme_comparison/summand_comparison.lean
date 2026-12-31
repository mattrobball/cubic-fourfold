module

public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- If `β : sliceExtension F ⟶ sliceExtension G` agrees strictly on summands with `α : F ⟶ G`
and satisfies `SummandStrictBaseChange`, then any slice inclusions `iF` and `iG` intertwine
`α` with `β` up to invertible modification. -/
theorem sliceInclusion_iso_of_summandStrictBaseChange {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    (α : F ⟶ G) (β : sliceExtension F ⟶ sliceExtension G)
    (hFun : ∀ (T : Scheme.{0}) (g : T ⟶ S),
      ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g)))
    (hBC : SummandStrictBaseChange α β hFun)
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hiF : IsSliceInclusion.{1, 0, w, 1} F iF)
    (hiG : IsSliceInclusion.{1, 0, w, 1} G iG) :
    Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft β ≅ α ≫ iG) := by
  refine nonempty_sliceInclusion_iso_of_coherent hiF hiG α β
    (fun R g => eqToIso (hFun R g)) ?_
  intro R R' f g x fOver
  have heq : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {K₁ K₂ : A ⥤ B}
      (h : K₁ = K₂) (z : A), (eqToIso h).hom.app z = eqToHom (Functor.congr_obj h z) := by
    rintro _ _ _ _ _ _ rfl _; rfl
  have h := congrArg Iso.inv ((summandStrictBaseChange_iff.1 hBC) R' R f g x)
  dsimp only [Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv] at h
  rw [heq, heq]
  dsimp only [eqToIso.hom, eqToHom_refl]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [eqToHom_map]
  refine (Iso.inv_comp_eq (eqToIso (congrArg (((sliceExtension G).map f.op.toLoc).toFunctor.obj)
    (Functor.congr_obj (hFun R g) x))).symm).mpr ?_
  rw [Pseudofunctor.StrongTrans.naturalityObjIso_inv,
    Pseudofunctor.StrongTrans.naturalityObjIso_inv, Category.assoc] at h
  exact h.symm

end HodgeAtoms.Stack
