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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_preimage
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans



namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {T : Grp (Over S)}





/-- On a family fixed strictly under the torus action, the original
normalized comparison induces the canonical comparison on the prestable
base, even at objects lifting only up to isomorphism. -/
theorem bigJFixed_path_image {U F X : StackOver S} {B D : StackInGroupoids.{0}}
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hT : IsSplitTorusOver T) (q : StackOver.Hom U F)
    {g p : X.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (ψ : g ≅ p)
    (a b : D.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) (hi : a ≫ p = b ≫ p)
    (m : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (r : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hb : m ≫ b = r) (ea : r ≅ m ≫ a)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt ea.hom ⟨op V⟩ y = eqToHom e)
    (hs : ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp a =
          ((groupSchemeActionProductMap T.X q).left.vcomp m).vcomp b)
    (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (x : U.X.toSchPseudofunctor.obj ⟨op V⟩) (u : y.snd ≅ (q.left.app ⟨op V⟩).toFunctor.obj x) :
    let c := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b ψ ≪≫ eqToIso hi.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a ψ.symm
    let ep := eqToIso hb.symm
    (g.app ⟨op V⟩).toFunctor.map (cellAt ep.inv ⟨op V⟩ y) =
      cellAt c.hom ⟨op V⟩ ((m.app ⟨op V⟩).toFunctor.obj y) ≫
        (g.app ⟨op V⟩).toFunctor.map (cellAt ea.inv ⟨op V⟩ y) := by
  let l := (groupSchemeActionProductMap T.X q).left
  have hh : l.vcomp r = l.vcomp (m ≫ a) := by
    subst r
    exact (Category.assoc (obj := StackInGroupoids.{0}) l m b).symm.trans
      (hs.symm.trans (Category.assoc (obj := StackInGroupoids.{0}) l m a))
  obtain ⟨w,⟨uw⟩⟩ := bigJFixed_product_preimage T.X q V y x u
  exact bigJFixed_path_object ψ a b hi m r (eqToIso hb.symm) ea ⟨op V⟩ y
    ((l.app ⟨op V⟩).toFunctor.obj w) uw ⟨_,eqToHom_strongTrans_app hb ⟨op V⟩ _⟩
    (bigJFixed_unit_unique hDM hSep hT q ea hu hh ⟨op V⟩ w)
end HodgeAtoms.Stack
