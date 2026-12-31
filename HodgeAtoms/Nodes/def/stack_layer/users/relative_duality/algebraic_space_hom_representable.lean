module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.alg_space_scheme_two_fibre_product

/-! # Maps from algebraic spaces to algebraic stacks are representable

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…dm_stack_qcoh_derived_category.algebraic_space_hom_representable` (stated there over
`Spec ℂ` at universe 0).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks `a : V ⟶ X` from (the stack of) an algebraic space `V` to an algebraic
stack `X` is representable by algebraic spaces: for every scheme `T` and every `t : h_T ⟶ X`,
the 2-fibre product `V ×_X h_T` is represented by an algebraic space. This holds because the
diagonal of `X` is representable by algebraic spaces (Stacks Project, Tag 04XS and the section
"Representable morphisms of algebraic stacks"). -/
@[blueprint "def.stack_layer.users.relative_duality.algebraic_space_hom_representable"]
theorem algebraicSpaceHom_isRepresentable {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
    (V : AlgSpace.{u}) (a : StackInGroupoids.Hom (ofAlgSpace V) X) :
    IsRepresentableWith (fun _ _ _ => True) a := by
  refine ⟨fun T => inferInstance, X.isGroupoid, fun T t => ?_⟩
  obtain ⟨Y, ⟨e⟩⟩ := algSpaceSchemeTwoFibreProduct X hX (q := a) (g := t)
    (fun _ _ _ => True) (hX.diagonal T t)
  have hEquiv : ∀ b : Scheme.{u}ᵒᵖ, ((e.inv.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro ⟨b⟩
    let η := Iso.mk (e.counit.inv.as.app (.mk (op b))) (e.counit.hom.as.app (.mk (op b)))
      (congrArg (fun z => z.as.app (.mk (op b))) e.counit.inv_hom_id)
      (congrArg (fun z => z.as.app (.mk (op b))) e.counit.hom_inv_id)
    let ε := Iso.mk (e.unit.inv.as.app (.mk (op b))) (e.unit.hom.as.app (.mk (op b)))
      (congrArg (fun z => z.as.app (.mk (op b))) e.unit.inv_hom_id)
      (congrArg (fun z => z.as.app (.mk (op b))) e.unit.hom_inv_id)
    exact Functor.IsEquivalence.mk' (e.hom.app (.mk (op b))).toFunctor
      (by simpa using CategoryTheory.Cat.Hom.toNatIso η)
      (by simpa using CategoryTheory.Cat.Hom.toNatIso ε)
  exact ⟨{
    space := Y.obj
    isAlgebraicSpace := Y.property
    equiv := fun b => (e.inv.app ⟨b⟩).toFunctor
    isEquivalence := hEquiv
    naturality := fun {b b'} u => CategoryTheory.Cat.Hom.toNatIso (e.inv.naturality u.toLoc) },
    trivial⟩

end HodgeAtoms.Stack
