module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.addCommGrp_forget_preservesSheafification_locally_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.addCommGrp_forget_preservesSheafification_locally_surjective

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

/-- If sheafification of presheaves of sets exists and inverts exactly the locally bijective
maps, then the forgetful functor from abelian groups to sets preserves sheafification. -/
@[blueprint "addCommGrp_forget_preservesSheafification"]
theorem addCommGrp_forget_preservesSheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [HasWeakSheafify J AddCommGrpCat.{w}] :
    J.PreservesSheafification (forget AddCommGrpCat.{w}) := by
  constructor
  intro P₁ P₂ f hf
  change J.W (Functor.whiskerRight f (forget AddCommGrpCat.{w}))
  rw [J.W_iff_isLocallyBijective]
  constructor
  · exact (Presheaf.isLocallyInjective_forget_iff J f).2
      (addCommGrp_forget_preservesSheafification_locally_injective J f hf)
  · exact (Presheaf.isLocallySurjective_iff_whisker_forget J f).1
      (addCommGrp_forget_preservesSheafification_locally_surjective J f hf)

end HodgeAtoms.Stack
