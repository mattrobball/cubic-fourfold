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
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans



namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {T : Grp (Over S)}



/-- Two comparisons from an action product into a separated
Deligne-Mumford stack coincide if they agree over the torus unit. -/
theorem bigJFixed_torus_cell (M X : StackOver S) (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X) (hT : IsSplitTorusOver T)
    {f g : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    (α β : f ≅ g)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        cellAt α.hom ⟨op V⟩ y = cellAt β.hom ⟨op V⟩ y) :
    α = β := by
  let F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
  let δ := α.hom ≫ β.inv
  suffices hh : δ = 𝟙 f by
    apply Iso.ext
    exact (cancel_mono β.inv).mp (hh.trans β.hom_inv_id.symm)
  ext ⟨⟨V⟩⟩ y
  let U : Over S := Over.mk (y.fst.down.as ≫ T.X.hom)
  let W := pullback T.X.hom U.hom
  let e : V ⟶ W := pullback.lift (U.hom ≫ (MonObj.one (X := T.X)).left) (𝟙 V)
    (by simp [Category.assoc, Over.w])
  obtain ⟨z,t,hz,⟨l⟩⟩ := bigJFixed_torus_family M T.X y
  let w := (F.map e.op.toLoc).toFunctor.obj z
  have hw : w.fst.down.as = U.hom ≫ (MonObj.one (X := T.X)).left := by
    rw [show w.fst.down.as = e ≫ z.fst.down.as from groupSchemeActionProduct_map_fst e.op z,hz]
    exact pullback.lift_fst _ _ _
  have he : cellAt δ ⟨op V⟩ w = 𝟙 _ := by
    change cellAt α.hom _ w ≫ cellAt β.inv _ w = _
    rw [hu V w (by rw [hw]; simp [Category.assoc]; rfl)]
    exact congrArg (fun a => cellAt a ⟨op V⟩ w) β.hom_inv_id
  have ht := bigJFixed_torus_faithful X hDM hSep hT U (cellAt δ _ z)
    ((bigJFixed_cell_restrict f δ e.op.toLoc z).mpr he) t
  have hn := (bigJFixed_cell_restrict f δ t.op.toLoc z).mp ht
  have hnat : (f.app ⟨op V⟩).toFunctor.map l.hom ≫ cellAt δ ⟨op V⟩ y =
      cellAt δ ⟨op V⟩ ((F.map t.op.toLoc).toFunctor.obj z) ≫ (f.app ⟨op V⟩).toFunctor.map l.hom :=
    (δ.as.app ⟨op V⟩).toNatTrans.naturality l.hom
  change cellAt δ ⟨op V⟩ y = 𝟙 _
  apply (cancel_epi ((f.app ⟨op V⟩).toFunctor.map l.hom)).mp
  erw [hnat,hn,Category.id_comp,Category.comp_id]

end HodgeAtoms.Stack
