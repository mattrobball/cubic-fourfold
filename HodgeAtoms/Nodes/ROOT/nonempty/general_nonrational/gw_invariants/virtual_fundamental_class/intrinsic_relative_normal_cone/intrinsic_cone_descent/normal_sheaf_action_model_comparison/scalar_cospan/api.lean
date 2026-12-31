module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.def.picard_stack_scalar_compatible_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q L : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- A scalar-compatible fibrewise equivalence from `P` to `Q` exists when both `P` and `Q`
admit scalar-compatible fibrewise equivalences to a common stack `L`. -/
theorem PicardStackScalarCompatibility.exists_equivalence_of_cospan
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (LL : StructureSheafLinearPicardStack J O L)
    (F : PicardStackMorphism P L
      (fun c => LP.monoidal c.as.unop) (fun c => LL.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LL.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LL.restrictionMonoidal f))
    (G : PicardStackMorphism Q L
      (fun c => LQ.monoidal c.as.unop) (fun c => LL.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LL.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LL.restrictionMonoidal f))
    (hF : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (hG : ∀ c : C, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (KF : PicardStackScalarCompatibility LP LL F)
    (KG : PicardStackScalarCompatibility LQ LL G) :
    ∃ H : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
      (∀ c : C, (H.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility LP LQ H) := by
  obtain ⟨Ginv, Kinv, h1, h2⟩ :=
    PicardStackScalarCompatibility.exists_inverse LQ LL G KG hG
  refine ⟨F.comp Ginv, ?_, ?_⟩
  · intro c
    obtain ⟨e1, he1, -⟩ := h1
    obtain ⟨e2, he2, -⟩ := h2
    have hGinv : (Ginv.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk'
        (G.toStrongTrans.app ⟨op c⟩).toFunctor
        (Cat.Hom.toNatIso
          (@asIso _ _ _ _ (e2.app ⟨op c⟩) (he2 ⟨op c⟩))).symm
        (Cat.Hom.toNatIso
          (@asIso _ _ _ _ (e1.app ⟨op c⟩) (he1 ⟨op c⟩)))
    letI : (Ginv.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence := hGinv
    letI : (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence := hF c
    exact Functor.isEquivalence_trans
      (F.toStrongTrans.app ⟨op c⟩).toFunctor
      (Ginv.toStrongTrans.app ⟨op c⟩).toFunctor
  · exact ⟨PicardStackScalarCompatibility.comp LP LL LQ F Ginv KF Kinv⟩

end HodgeAtoms.Stack
