module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.basic_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A total model of a pseudofunctor `Q₀` on the total category of a stack
`X`: an ambient stack in groupoids over the base scheme, its projection to
`X`, and an equivalence of its total category with that of `Q₀` over `X`. -/
structure TotalModel (X : StackInGroupoids.{0})
    (Q₀ : Pseudofunctor (LocallyDiscrete (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ)
      Cat.{1, 1}) : Type 2 where
  ambient : StackInGroupoids.{0}
  proj : StackInGroupoids.Hom ambient X
  equiv : ambient.toSchPseudofunctor.CoGrothendieck ≌ Q₀.CoGrothendieck
  over : equiv.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q₀ =
    Pseudofunctor.CoGrothendieck.map proj

/-- Every groupoid-valued, locally small pseudofunctor on the total category
of a stack, which is a stack for the induced fppf topology, has a total
model. -/
theorem totalModel_nonempty (X : StackInGroupoids.{0})
    (Q₀ : Pseudofunctor (LocallyDiscrete (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ)
      Cat.{1, 1})
    [∀ b, LocallySmall.{0} (Q₀.obj b)] [∀ b, IsGroupoid (Q₀.obj b)]
    (hQ₀stk : Q₀.IsStack ((Pseudofunctor.CoGrothendieck.forget
      X.toSchPseudofunctor).inducedTopology Scheme.fppfTopology)) :
    Nonempty (TotalModel X Q₀) := by
  classical
  let Q := Pseudofunctor.shrinkHoms.{0} Q₀
  haveI : (Stack.shrinkHomsTotalComparison Q₀).Faithful := {
    map_injective := fun {X' Y'} {f g} h => by
      obtain ⟨hb, hf⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 h
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
      apply (ShrinkHoms.inverse (Q₀.obj ⟨op X'.base⟩)).map_injective
      erw [Functor.map_comp, eqToHom_map]
      exact hf }
  haveI : (Stack.shrinkHomsTotalComparison Q₀).Full := {
    map_surjective := fun {X' Y'} φ => by
      refine ⟨⟨φ.base, (ShrinkHoms.functor (Q₀.obj ⟨op X'.base⟩)).map φ.fiber⟩, ?_⟩
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      exact (Stack.shrinkHoms_inverse_map_functor_map φ.fiber).trans
        (Category.comp_id _).symm }
  haveI : (Stack.shrinkHomsTotalComparison Q₀).EssSurj := {
    mem_essImage := fun X' =>
      ⟨⟨X'.base, ShrinkHoms.toShrinkHoms X'.fiber⟩, ⟨Iso.refl _⟩⟩ }
  haveI : (Stack.shrinkHomsTotalComparison Q₀).IsEquivalence := {}
  let eQ : Q.CoGrothendieck ≌ Q₀.CoGrothendieck :=
    (Stack.shrinkHomsTotalComparison Q₀).asEquivalence
  have heQover : eQ.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q₀ =
      Pseudofunctor.CoGrothendieck.forget Q := rfl
  have hQgrp : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      IsGroupoid (Q.obj ⟨op x⟩) :=
    fun x => shrinkHoms_isGroupoid_of_isGroupoid Q₀ ⟨op x⟩
  have hQstk : Q.IsStack ((Pseudofunctor.CoGrothendieck.forget
      X.toSchPseudofunctor).inducedTopology Scheme.fppfTopology) :=
    SmoothAmbientConeQuotient.shrinkHoms_isStack_of_isStack _ Q₀ hQ₀stk
  have hTot := totalStack_isStack Scheme.fppfTopology X.toSchPseudofunctor Q
    (fun T => X.isGroupoid T) hQgrp X.isStack hQstk
  haveI : (totalStackComparison Q).IsEquivalence := totalStackComparison_isEquivalence Q
  let eT : (totalStack Q).CoGrothendieck ≌ Q.CoGrothendieck :=
    (totalStackComparison Q).asEquivalence
  refine ⟨{
            ambient := { toSchPseudofunctor := totalStack Q, isGroupoid := hTot.1, isStack := hTot.2 },
            proj := totalStackProj Q, equiv := eT.trans eQ, over := ?_ }⟩
  show (eT.functor ⋙ eQ.functor) ⋙ Pseudofunctor.CoGrothendieck.forget Q₀ =
    Pseudofunctor.CoGrothendieck.map (totalStackProj Q)
  rw [Functor.assoc, heQover]
  exact totalStackComparison_over Q

end HodgeAtoms.Stack
