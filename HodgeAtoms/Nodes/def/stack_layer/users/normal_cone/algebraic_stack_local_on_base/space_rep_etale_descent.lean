module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent_helpers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Algebraic-space representations of a morphism of stacks descend from a jointly surjective
étale family of scheme tests. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent"]
theorem spaceRep_descends_etale_local
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, Nonempty (SpaceRep f ((q i).vcomp t))) :
    Nonempty (SpaceRep f t) := by
  have hGroupoid : ∀ b : Scheme.{u}ᵒᵖ,
      IsGroupoid (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := by
    intro b
    exact twoFibreProduct_isGroupoid.{u, u + 1} f t F.isGroupoid (schemeStack T).isGroupoid b.unop
  have hThin := spaceRepFibresThin_of_etaleLocal f t U q hq_etale hq_joint hlocal
  haveI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    spaceRepIsoClassesSmall_of_etaleLocal f t U q hq_etale hq_joint hlocal
  have hAlg := spaceRepIsoClassesAlgSpace_of_etaleLocal f t U q hq_etale hq_joint hlocal
  exact spaceRep_from_isoClasses f t hAlg hGroupoid hThin

end HodgeAtoms.Stack
