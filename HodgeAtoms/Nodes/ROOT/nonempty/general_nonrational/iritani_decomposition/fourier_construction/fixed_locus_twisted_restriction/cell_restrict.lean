module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.aut_trivial_locus_isClosed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres

import HodgeAtoms.Nodes.def.stack_layer.dm_automorphism_trivial_locus
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {T : Grp (Over S)}


/-- The component of a modification becomes the identity under pullback
exactly when it is the identity at the pulled-back object. -/
theorem bigJFixed_cell_restrict {A B : SchPseudofunctor.{u}} (f : A ⟶ B) (α : f ⟶ f)
    {V W : LocallyDiscrete Scheme.{u}ᵒᵖ} (t : V ⟶ W) (z : A.obj V) :
    (B.map t).toFunctor.map (cellAt α V z) = 𝟙 _ ↔
      cellAt α W ((A.map t).toFunctor.obj z) = 𝟙 _ := by
  let e := (Cat.Hom.toNatIso (f.naturality t)).app z
  have he : cellAt α W ((A.map t).toFunctor.obj z) ≫ e.hom =
      e.hom ≫ (B.map t).toFunctor.map (cellAt α V z) :=
    congrArg (fun k => k.toNatTrans.app z) (α.as.naturality t)
  constructor
  · intro h
    apply (cancel_mono e.hom).mp
    erw [he,h,Category.comp_id,Category.id_comp]
  · intro h
    apply (cancel_epi e.hom).mp
    erw [← he,h,Category.id_comp,Category.comp_id]

end HodgeAtoms.Stack
