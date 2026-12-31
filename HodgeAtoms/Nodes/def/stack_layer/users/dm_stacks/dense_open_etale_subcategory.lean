module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The étale objects of a stack lying over a dense open subset of its points

New-layer restatement (stacks in groupoids on all schemes of a universe `u`, no base) of the old
`denseOpenEtaleSubcategory` (stated there for stacks over `Spec ℂ`; nothing in it uses the complex
numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X` and a dense open subset `A` of its point space `|X|`, the full
subcategory of the small étale site `X_et` on the étale objects `(V, v)` all of whose scheme points
land in `A`: for every scheme `T`, every morphism of algebraic spaces `g : T ⟶ V` and every point
`t` of `T`, the point of `X` given by `t` and the composite `h_T ⟶ V ⟶ X` lies in `A`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dense_open_etale_subcategory"]
def denseOpenEtaleSubcategory (X : StackInGroupoids.{u})
    (A : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ A.1)

end HodgeAtoms.Stack
