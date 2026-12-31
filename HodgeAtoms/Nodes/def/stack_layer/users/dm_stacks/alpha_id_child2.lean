module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-! # Evaluating a chart map represented by a scheme -/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `Y` on schemes, a morphism `f : V ⟶ U`, a strong transformation
`u : h_U ⟶ Y`, and a chart `obj` with any property `P` whose algebraic space is represented by
`V` and whose structural transformation is heterogeneously the composite `h_V ⟶ h_U ⟶ Y`,
evaluation at a point of `V` agrees with evaluation of `u` at its postcomposition with `f`. -/
@[blueprint "def.stack_layer.users.dm_stacks.alpha_id_child2"]
theorem openRestriction_functorLaws_alpha_id_v_app_obj (Y : SchPseudofunctor.{u})
    (V U : Scheme.{u}) (f : V ⟶ U)
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop)
    (obj : AlgebraicSpaceEtaleObject Y P)
    (hV : obj.V = AlgSpace.ofScheme.obj V)
    (hv : HEq obj.v (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) u))
    (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ V) :
    (obj.v.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk
          (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hV).symm x)))
      = (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ f))) := by
  cases obj with
  | mk A v hP =>
    have hA : A = AlgSpace.ofScheme.obj V := hV
    cases hA
    have hv' : v = Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) u := eq_of_heq hv
    calc
      (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
          ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) u).app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk x)) :=
        congrArg (fun t => (t.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))) hv'
      _ = (u.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ f))) := by
        let xV : (Pseudofunctor.ofPresheaf (yoneda.obj V)).obj ⟨B⟩ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) B).symm x
        let xU : (Pseudofunctor.ofPresheaf (yoneda.obj U)).obj ⟨B⟩ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) B).symm (x ≫ f)
        change (u.app ⟨B⟩).toFunctor.obj
            (((Pseudofunctor.ofPresheafMap (yoneda.map f)).app ⟨B⟩).toFunctor.obj xV) =
          (u.app ⟨B⟩).toFunctor.obj xU
        have hpoint :
            ((Pseudofunctor.ofPresheafMap (yoneda.map f)).app ⟨B⟩).toFunctor.obj xV = xU := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) B).injective
          rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
          simp [xV, xU, Pseudofunctor.ofPresheaf.objEquiv]
        simpa [xV, xU, Pseudofunctor.ofPresheaf_obj,
          Pseudofunctor.ofPresheaf.objEquiv] using congrArg ((u.app ⟨B⟩).toFunctor.obj) hpoint

end HodgeAtoms.Stack
