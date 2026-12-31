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
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans



namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {T : Grp (Over S)}




/-- A normalized comparison becomes the equality comparison on any
subfamily where its endpoints agree strictly after pullback. -/
theorem bigJFixed_unit_unique {U F X : StackOver S}
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hT : IsSplitTorusOver T) (q : StackOver.Hom U F)
    {f g : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    (α : f ≅ g)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt α.hom ⟨op V⟩ y = eqToHom e) :
    let l := (groupSchemeActionProductMap T.X q).left
    l.vcomp f = l.vcomp g →
      ∀ V (x : (groupSchemeActionProduct T.X U).X.toSchPseudofunctor.obj V),
      ∃ e, cellAt α.inv V ((l.app V).toFunctor.obj x) = eqToHom e := by
  intro l h
  let β := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l α
  have he : β = @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h := by
    refine bigJFixed_torus_cell U X hDM hSep hT β (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h) ?_
    intro V x hx
    let y := (l.app ⟨op V⟩).toFunctor.obj x
    have hy : y.fst.down.as = x.fst.down.as := by
      have hm := (groupSchemeActionProductMap_projections T.X q).1
      exact congrArg (fun a => ((a.app ⟨op V⟩).toFunctor.obj x).down.as) hm
    obtain ⟨e,he⟩ := hu V y (by rw [hy]; exact hx)
    exact he.trans (eqToHom_strongTrans_app h ⟨op V⟩ x).symm
  intro V x
  change ∃ e, cellAt β.inv V x = eqToHom e
  rw [he]
  exact ⟨_,eqToHom_strongTrans_app h.symm V x⟩
end HodgeAtoms.Stack
