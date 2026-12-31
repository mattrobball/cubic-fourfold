module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {Z X : StackOver S}

/-- The unit sections commute with base-preserving morphisms. -/
@[blueprint "HodgeAtoms.strictActionUnitLaw"]
theorem strictActionUnitLaw (f : StackOver.Hom Z X)
    (b : DmStackGroupAction (G := G) Z.X Z.toBase)
    (a : DmStackGroupAction (G := G) X.X X.toBase) :
    b.unitMap.vcomp (groupSchemeActionProductMap G f).left = f.left.vcomp a.unitMap := by
  have hidl : ∀ {P Q : SchPseudofunctor.{0}} (t : Pseudofunctor.StrongTrans P Q),
      (Pseudofunctor.StrongTrans.id P).vcomp t = t := by
    intro P Q t
    apply cat_strongTrans_ext
    · intro V
      show ((𝟙 P) ≫ t).app V = t.app V
      rw [Pseudofunctor.StrongTrans.comp_app]
      exact CategoryTheory.Category.id_comp _
    · intro a b' u x
      apply heq_of_eq
      show (((𝟙 P) ≫ t).naturality u).hom.toNatTrans.app x = (t.naturality u).hom.toNatTrans.app x
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.id_naturality_hom_app]
      simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      congr 1
  have hidr : ∀ {P Q : SchPseudofunctor.{0}} (t : Pseudofunctor.StrongTrans P Q),
      t.vcomp (Pseudofunctor.StrongTrans.id Q) = t := by
    intro P Q t
    apply cat_strongTrans_ext
    · intro V
      show (t ≫ (𝟙 Q)).app V = t.app V
      rw [Pseudofunctor.StrongTrans.comp_app]
      exact CategoryTheory.Category.comp_id _
    · intro a b' u x
      apply heq_of_eq
      show ((t ≫ (𝟙 Q)).naturality u).hom.toNatTrans.app x = (t.naturality u).hom.toNatTrans.app x
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.id_naturality_hom_app]
      exact (CategoryTheory.Category.comp_id _).trans rfl
  apply equivariantLinearization_hbq_action_product_hom_ext
  · calc (b.unitMap.vcomp (groupSchemeActionProductMap G f).left).vcomp (actFst (G := G) X.toBase)
        = b.unitMap.vcomp ((groupSchemeActionProductMap G f).left.vcomp (actFst (G := G) X.toBase)) :=
          strongTrans_vcomp_assoc _ _ _
      _ = b.unitMap.vcomp (actFst (G := G) Z.toBase) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp b.unitMap)
            (groupSchemeActionProductMap_projections G f).1
      _ = Z.toBase.vcomp (schemeStackMap ((Over.forget S).map (η[G]))) := b.unitMap_fst
      _ = f.left.vcomp (X.toBase.vcomp (schemeStackMap ((Over.forget S).map (η[G])))) := by
          rw [← show f.left.vcomp X.toBase = Z.toBase from Over.w f, strongTrans_vcomp_assoc]
      _ = (f.left.vcomp a.unitMap).vcomp (actFst (G := G) X.toBase) := by
          rw [strongTrans_vcomp_assoc, a.unitMap_fst]
  · calc (b.unitMap.vcomp (groupSchemeActionProductMap G f).left).vcomp
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩)
        = b.unitMap.vcomp ((groupSchemeActionProductMap G f).left.vcomp
            (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩)) :=
          strongTrans_vcomp_assoc _ _ _
      _ = b.unitMap.vcomp ((groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨Z.X, Z.toBase⟩).vcomp f.left) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp b.unitMap)
            (groupSchemeActionProductMap_projections G f).2
      _ = (b.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨Z.X, Z.toBase⟩)).vcomp f.left :=
          (strongTrans_vcomp_assoc _ _ _).symm
      _ = f.left := by
          rw [b.unitMap_snd]; exact hidl _
      _ = f.left.vcomp (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor) := (hidr f.left).symm
      _ = (f.left.vcomp a.unitMap).vcomp
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩) := by
          rw [strongTrans_vcomp_assoc, a.unitMap_snd]


end HodgeAtoms
