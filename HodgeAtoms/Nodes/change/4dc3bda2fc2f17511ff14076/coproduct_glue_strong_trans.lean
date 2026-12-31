module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

/-- Strong transformations from the stacks of the summands of a coproduct scheme into a stack in
groupoids glue to a strong transformation from the stack of the coproduct scheme. -/
@[blueprint "coproduct_glue_strong_trans"]
theorem coproduct_glueStrongTrans_of_summands (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) :
    ∃ qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor, ∀ i,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)) := by
  classical
  -- Evaluation of a strong transformation composed with a scheme-stack map is the pullback of
  -- the evaluation: `eval(h_ι ≫ η) ≅ ι^* eval(η)`, by the 2-Yoneda evaluation computation.
  have eval_sq : ∀ {S T : Scheme.{u}} (ι : T ⟶ S)
      (η : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor),
      Nonempty ((StackInGroupoids.yonedaEquiv T X).functor.obj
          (Pseudofunctor.StrongTrans.vcomp (schemeStackMap ι) η) ≅
        (X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
          ((StackInGroupoids.yonedaEquiv S X).functor.obj η)) := by
    intro S T ι η
    refine ⟨?_⟩
    show (η.app (.mk (op T))).toFunctor.obj
        (((schemeStackMap ι).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))) ≅
      (X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
        ((η.app (.mk (op S))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S)))
    have halpha : ((schemeStackMap ι).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T)) =
        ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T ≫ ι)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      refine (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective ?_
      rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
        Equiv.apply_symm_apply]
      rfl
    rw [halpha]
    have hP : ((schemeStack S).toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S)) =
        ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T ≫ ι)) := rfl
    rw [← hP]
    exact (Cat.Hom.toNatIso (η.naturality ι.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm (𝟙 S))
  -- Evaluate each `q i` at the identity (2-Yoneda), glue the evaluations, and pull back.
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack X U
    (fun i => (StackInGroupoids.yonedaEquiv (U i) X).functor.obj (q i))
  let qσ := (StackInGroupoids.yonedaEquiv (∐ U) X).inverse.obj x₀
  refine ⟨qσ, fun i => ?_⟩
  obtain ⟨i₁⟩ := eval_sq (Limits.Sigma.ι U i) qσ
  obtain ⟨i₂⟩ := hx₀ i
  exact ⟨(StackInGroupoids.yonedaEquiv (U i) X).fullyFaithfulFunctor.preimageIso
    (i₁ ≪≫
      ((X.toSchPseudofunctor.map (Limits.Sigma.ι U i).op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv (∐ U) X).counitIso.app x₀)) ≪≫ i₂)⟩

end HodgeAtoms.Stack
