module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_is_coproduct_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».holds_via_some_smooth_of_cofan

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Smoothness of the projection is independent of which equivalent representation of the total
fibre is used. -/
@[blueprint "coproduct_smooth_space_rep_of_summands"]
theorem coproductSmooth_spaceRep_of_summands (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (R : SpaceRep qσ t) (Ri : ∀ i, SpaceRep (q i) t)
    (hSmooth : ∀ i, HoldsViaSome @Smooth (Ri i).toBase) :
    HoldsViaSome @Smooth R.toBase := by
  obtain ⟨ι, ⟨hι⟩, hιb⟩ :=
    coproductSpaceRep_isCoproduct_of_summands X.toSchPseudofunctor U q qσ hcompat t R Ri
  refine holdsViaSome_smooth_of_cofan ι hι R.toBase fun i => ?_
  rw [hιb i]
  exact hSmooth i

end HodgeAtoms.Stack
