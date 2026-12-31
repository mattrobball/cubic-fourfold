module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Types.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Representatives of rational sections of a module on a stack

New-layer restatement (stacks in groupoids on all schemes of a universe `u`, no base) of the old
`rationalSectionRepresentative` (stated there for stacks over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- A representative of a rational section of an `O_X`-module `F` on a stack in groupoids `X`: a
dense open subset `A` of the point space `|X|` together with a section of `F` over the étale
objects of `X` lying over `A` (a compatible family of sections of `F` on the full subcategory of the
small étale site on those objects). -/
@[blueprint "def.stack_layer.users.dm_stacks.rational_section_representative"]
structure rationalSectionRepresentative (X : StackInGroupoids.{u})
    (F : SheafOfModules.{v} (structureSheaf X.toSchPseudofunctor)) : Type (max (u + 1) v) where
  /-- The dense open on which the section is defined. -/
  denseOpen : {s : Set (dmFiniteTypeProperStacks.points X) //
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s}
  /-- The compatible family on the étale objects lying over the dense open. -/
  sectionData :
    ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme X T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ denseOpen.val)).op ⋙
      F.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{v}).sections

end HodgeAtoms.Stack
