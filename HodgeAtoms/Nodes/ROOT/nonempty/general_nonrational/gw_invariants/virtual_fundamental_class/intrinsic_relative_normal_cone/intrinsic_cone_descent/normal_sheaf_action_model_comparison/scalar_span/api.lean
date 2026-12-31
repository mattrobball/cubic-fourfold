module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.def.picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.picardStackMorphism_comp_left_inverse_isIsomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q L : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- A span of scalar-compatible fibrewise equivalences induces a scalar-compatible
fibrewise equivalence between its targets making the triangle commute up to isomorphism. -/
theorem PicardStackScalarCompatibility.exists_equivalence_of_span
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (LL : StructureSheafLinearPicardStack J O L)
    (F : PicardStackMorphism L P
      (fun c => LL.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LL.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LL.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (G : PicardStackMorphism L Q
      (fun c => LL.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LL.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LL.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (hF : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (hG : ∀ c : C, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (KF : PicardStackScalarCompatibility LL LP F)
    (KG : PicardStackScalarCompatibility LL LQ G) :
    ∃ H : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
      (∀ c : C, (H.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility LP LQ H) ∧ (F.comp H).IsIsomorphic G := by
  obtain ⟨Finv, Kinv, h1, h2⟩ :=
    PicardStackScalarCompatibility.exists_inverse LL LP F KF hF
  refine ⟨Finv.comp G, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨e1, he1, -⟩ := h1
    obtain ⟨e2, he2, -⟩ := h2
    have hFinv : (Finv.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk'
        (F.toStrongTrans.app ⟨op c⟩).toFunctor
        (Cat.Hom.toNatIso
          (@asIso _ _ _ _ (e2.app ⟨op c⟩) (he2 ⟨op c⟩))).symm
        (Cat.Hom.toNatIso
          (@asIso _ _ _ _ (e1.app ⟨op c⟩) (he1 ⟨op c⟩)))
    letI : (Finv.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence := hFinv
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence := hG c
    exact Functor.isEquivalence_trans
      (Finv.toStrongTrans.app ⟨op c⟩).toFunctor
      (G.toStrongTrans.app ⟨op c⟩).toFunctor
  · exact ⟨PicardStackScalarCompatibility.comp LP LL LQ Finv G Kinv KG⟩
  · exact picardStackMorphism_comp_left_inverse_isIsomorphic F Finv G h1

end HodgeAtoms.Stack
