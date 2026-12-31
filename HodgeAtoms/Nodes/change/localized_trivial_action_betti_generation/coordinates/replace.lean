module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem exists_schemeProduct_equiv_over_iso {S : Scheme.{0}} {A B : Over S}
    (e : A ≅ B) (X : StackOver S) :
    let U : StackOver S := ⟨schemeStack A.left, schemeStackMap A.hom⟩
    let V : StackOver S := ⟨schemeStack B.left, schemeStackMap B.hom⟩
    ∃ ψ : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL U) (toBaseHomL X))
      (StackOver.twoFibreProduct (toBaseHomL V) (toBaseHomL X)),
      ψ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL V) (toBaseHomL X)).left)
        ((StackOver.twoFibreProductFst (toBaseHomL U) (toBaseHomL X)).left.vcomp
          (schemeStackMap e.hom.left))) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL V) (toBaseHomL X)).left)
        (StackOver.twoFibreProductSnd (toBaseHomL U) (toBaseHomL X)).left) := by
  intro U V
  have hw : (schemeStackMap e.hom.left).vcomp (schemeStackMap B.hom) = schemeStackMap A.hom := by
    rw [← schemeStackMap_comp_eq, Over.w e.hom]
  let f : StackOver.Hom U V := Over.homMk (schemeStackMap e.hom.left) hw
  have hf : f.left.IsFiberwiseEquiv := by
    have : IsIso e.hom.left :=
      ⟨⟨e.inv.left, by rw [← Over.comp_left, e.hom_inv_id]; rfl,
        by rw [← Over.comp_left, e.inv_hom_id]; rfl⟩⟩
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact schemeStackMap_isEquivalence e.hom.left ⟨op T⟩
  exact exists_twoFibreProduct_replace_fst (Y := X) f hf

end HodgeAtoms.Stack
