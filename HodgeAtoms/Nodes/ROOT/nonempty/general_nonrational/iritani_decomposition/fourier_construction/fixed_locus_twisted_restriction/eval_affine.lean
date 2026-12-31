module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Evaluation at the initial object uniquely determines a compatible section. -/
theorem bigJFixed_initial_sections {C : Type*} [Category* C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat.{0} R) {x : C} (hx : IsInitial x) :
    Function.Bijective (fun s : ModuleCat.sectionsSubmodule F => s.val x) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext y
    exact (s.property (hx.to y)).symm.trans
      ((congrArg (F.map (hx.to y)) h).trans (t.property (hx.to y)))
  · intro v
    refine ⟨⟨fun y => F.map (hx.to y) v, ?_⟩, ?_⟩
    · intro y z f
      change (F.map (hx.to y) ≫ F.map f) v = _
      rw [← F.map_comp, hx.hom_ext (hx.to y ≫ f) (hx.to z)]
    · change F.map (hx.to x) v = v
      rw [hx.hom_ext (hx.to x) (𝟙 x), F.map_id]
      rfl

/-- On a scheme chart the small étale realization has exactly the big-site
sections at the identity test, with the specified evaluation on families. -/
theorem bigJFixed_eval_affine {Y : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule Y)
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj T,t,ht⟩
    let x := CategoryTheory.Functor.Elements.initialYonedaObj T
    let w : Y.toSchPseudofunctor.CoGrothendieck := ⟨T,(t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    ∃ e : M.carrier.val.obj (op w) ≃ (stackFiniteLocallyFree_toEtale M).val.obj (op V),
      ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V),
        e (s.val x) = stackFiniteLocallyFree_toEtaleSection M (op V) s := by
  intro V x w
  let b := Equiv.ofBijective _ (bigJFixed_initial_sections (etaleSectionsFunctor M.carrier V)
    (CategoryTheory.Functor.Elements.isInitialYonedaObj T))
  let c := Equiv.ofBijective _ (stackFiniteLocallyFree_toEtaleSection_bijective M (op V))
  refine ⟨b.symm.trans c, fun s => ?_⟩
  exact congrArg c (b.symm_apply_apply s)
end HodgeAtoms.Stack
