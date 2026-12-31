module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleTotal_isStack
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)



/-- The projective bundle `P_Y(F)` of lines in a finite locally free module `F` on a DM stack
`Y` over `S`, as a stack over `S`: the total stack of the pseudofunctor of projective-bundle
section sets on the Grothendieck category of `Y`, with structure map through `Y`. Its
projection is `stackProjectiveBundleProj`; the section carried by a test object is
`stackProjectiveBundleSection`. -/
def stackProjectiveBundleStack {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) : StackOver S :=
  ⟨⟨totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (stackProjectiveBundleSections hY F hF)),
    (stackProjectiveBundleTotal_isStack hY F hF).1, (stackProjectiveBundleTotal_isStack hY F hF).2⟩,
    (totalStackProj _).vcomp Y.toBase⟩







end HodgeAtoms.Stack
