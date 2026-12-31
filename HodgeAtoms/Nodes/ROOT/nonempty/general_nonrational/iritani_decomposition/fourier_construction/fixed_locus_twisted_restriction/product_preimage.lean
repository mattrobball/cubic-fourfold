module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.aut_trivial_locus_isClosed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres

import HodgeAtoms.Nodes.def.stack_layer.dm_automorphism_trivial_locus
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_restrict
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_cell
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans



namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {T : Grp (Over S)}





/-- A point of the torus product lifts up to isomorphism whenever its
second projection lifts up to isomorphism. -/
theorem bigJFixed_product_preimage {U F : StackOver S}
    (G : Over S) (q : StackOver.Hom U F) (V : Scheme.{0})
    (y : (groupSchemeActionProduct G F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (x : U.X.toSchPseudofunctor.obj ⟨op V⟩)
    (u : y.snd ≅ (q.left.app ⟨op V⟩).toFunctor.obj x) :
    ∃ w : (groupSchemeActionProduct G U).X.toSchPseudofunctor.obj ⟨op V⟩,
      Nonempty (y ≅ ((groupSchemeActionProductMap G q).left.app ⟨op V⟩).toFunctor.obj w) := by
  have hq : q.left.vcomp F.toBase = U.toBase := Over.w q
  have h := congrArg (fun f => (f.app ⟨op V⟩).toFunctor.obj x) hq
  let w : (groupSchemeActionProduct G U).X.toSchPseudofunctor.obj ⟨op V⟩ :=
    ⟨y.fst,x,y.iso ≪≫ (F.toBase.app ⟨op V⟩).toFunctor.mapIso u ≪≫ eqToIso h⟩
  let z := ((groupSchemeActionProductMap G q).left.app ⟨op V⟩).toFunctor.obj w
  have hf : z.fst = y.fst :=
    congrArg (fun f => (f.app ⟨op V⟩).toFunctor.obj w) (groupSchemeActionProductMap_projections G q).1
  have hs : z.snd = (q.left.app ⟨op V⟩).toFunctor.obj x :=
    congrArg (fun f => (f.app ⟨op V⟩).toFunctor.obj w) (groupSchemeActionProductMap_projections G q).2
  have hh : ∀ a b : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩, Subsingleton (a ⟶ b) := by
    rw [schemeStack_toSchPseudofunctor]
    intro a b
    infer_instance
  exact ⟨w,⟨CategoricalPullback.mkIso (eqToIso hf.symm) (u ≪≫ eqToIso hs.symm) ((hh _ _).elim _ _)⟩⟩

end HodgeAtoms.Stack
