module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.Concepts.whiskered_section_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition_comparison_associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

universe w

/-- Composition of the inverse-image comparisons of two isomorphisms of inverse-image functors. -/
@[blueprint "inverse_image_two_morphism_comparison_comp_app"]
theorem inverseImageTwoMorphismComparison_comp_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {f g h : GeometricMorphism J K}
    (x : f.L ≅ g.L) (y : g.L ≅ h.L) (R : Sheaf J CommRingCat.{w}) :
    (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage x)).hom.app R ≫
        (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage y)).hom.app R =
      (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage (x ≪≫ y))).hom.app R := by
  have hx := (geometricIsoFromInverseImage_projections (f := f) (g := g) x).1
  have hy := (geometricIsoFromInverseImage_projections (f := g) (g := h) y).1
  have key := twoMorphismComparisonFunctoriality.2 f g h
    (geometricIsoFromInverseImage x) (geometricIsoFromInverseImage y)
  rw [hx, hy] at key
  rw [key]
  rfl

variable {Cv Cd Cw : Type w} [Category.{w} Cv] [Category.{w} Cd] [Category.{w} Cw]
  {Jv : GrothendieckTopology Cv} {Jd : GrothendieckTopology Cd} {Jw : GrothendieckTopology Cw}
  {RV : Sheaf Jv CommRingCat.{w}} {RW : Sheaf Jw CommRingCat.{w}} {RD : Sheaf Jd CommRingCat.{w}}
  (ev : RingedToposMorphism RV RW) (ed : RingedToposMorphism RD RW)
  (e1 e2 : RingedToposMorphism RW RD)
  (α1 : RingedToposMorphism.Iso (e1.comp ed) (RingedToposMorphism.id RW))
  (α2 : RingedToposMorphism.Iso (e2.comp ed) (RingedToposMorphism.id RW))

/-- If the two associativity compatibilities coming from the two retractions agree
after whiskering the comparison of the two first factors, then composing the
structure map of `ev` with either induced section gives the same ring-sheaf map. -/
@[blueprint "structure_sheaf_section_comp_eq_of_compat"]
theorem structureSheafSection_comp_eq_of_compat
    (β : RingedToposMorphism.Iso (ev.comp e1) (ev.comp e2))
    (hcompat : (RingedToposMorphism.associator ev e1 ed).trans (ringedToposCompWhiskerSecondIso ev α1)
      = (ringedToposCompWhiskerFirstIso β ed).trans
        ((RingedToposMorphism.associator ev e2 ed).trans (ringedToposCompWhiskerSecondIso ev α2))) :
    ev.structureMap ≫ (structureSheafSectionOfRingedRetraction e1 ed α1).1 =
      ev.structureMap ≫ (structureSheafSectionOfRingedRetraction e2 ed α2).1 := by
  have hα : Functor.associator ev.geometric.L e1.geometric.L ed.geometric.L ≪≫
        Functor.isoWhiskerLeft ev.geometric.L α1.toGeometricIso.alpha =
      Functor.isoWhiskerRight β.toGeometricIso.alpha ed.geometric.L ≪≫
        Functor.associator ev.geometric.L e2.geometric.L ed.geometric.L ≪≫
          Functor.isoWhiskerLeft ev.geometric.L α2.toGeometricIso.alpha := by
    have h := congrArg (fun t => t.toGeometricIso.alpha) hcompat
    simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposCompWhiskerSecondIso_alpha,
      ringedToposCompWhiskerFirstIso_alpha] at h
    have ha : ∀ e : RingedToposMorphism RW RD,
        (RingedToposMorphism.associator ev e ed).toGeometricIso.alpha =
          Functor.associator ev.geometric.L e.geometric.L ed.geometric.L := fun e =>
      (geometricIsoFromInverseImage_projections
        (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e.geometric) ed.geometric)
        (g := GeometricMorphism.comp ev.geometric (GeometricMorphism.comp e.geometric ed.geometric))
        (Functor.associator ev.geometric.L e.geometric.L ed.geometric.L)).1
    rw [ha, ha] at h
    exact h
  have hb := β.structureMap_compat
  rw [comp_structureMap, comp_structureMap] at hb
  rw [structureSheafSectionOfRingedRetraction_fst, structureSheafSectionOfRingedRetraction_fst]
  refine whiskeredSection_comp_eq (ringedInverseImage ed.geometric)
    (inverseImageIdentityComparison Jw)
    (inverseImageTwoMorphismComparison α1.toGeometricIso)
    (inverseImageTwoMorphismComparison α2.toGeometricIso)
    (inverseImageCompositionComparison e1.geometric ed.geometric).hom
    (inverseImageCompositionComparison e2.geometric ed.geometric).hom
    ev.structureMap e1.structureMap e2.structureMap
    ((inverseImageCompositionComparison ev.geometric e1.geometric).hom.app RV)
    ((inverseImageCompositionComparison ev.geometric e2.geometric).hom.app RV)
    ((inverseImageTwoMorphismComparison β.toGeometricIso).hom.app RV)
    (NatIso.hom_app_isIso (inverseImageCompositionComparison ev.geometric e1.geometric) RV) hb
    _ _ _ _
    (NatIso.hom_app_isIso (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage
      (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e1.geometric) ed.geometric)
      (g := GeometricMorphism.comp ev.geometric (GeometricMorphism.comp e1.geometric ed.geometric))
      (Functor.associator ev.geometric.L e1.geometric.L ed.geometric.L))) RV)
    (NatIso.hom_app_isIso (inverseImageCompositionComparison ev.geometric
      (GeometricMorphism.comp e1.geometric ed.geometric)) RV)
    _ _ _ _ _ _
    (inverseImageCompositionComparison_associator ev e1 ed)
    (inverseImageCompositionComparison_associator ev e2 ed)
    (inverseImageCompositionComparison_whiskerLeft (f := ev.geometric)
      (g := (e1.comp ed).geometric) (g' := (RingedToposMorphism.id RW).geometric)
      α1.toGeometricIso RV)
    (inverseImageCompositionComparison_whiskerLeft (f := ev.geometric)
      (g := (e2.comp ed).geometric) (g' := (RingedToposMorphism.id RW).geometric)
      α2.toGeometricIso RV)
    (inverseImageCompositionComparison_whiskerRight (f := (ev.comp e1).geometric)
      (f' := (ev.comp e2).geometric) (g := ed.geometric) β.toGeometricIso RV)
    ?_
  have h1 := inverseImageTwoMorphismComparison_comp_app
    (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e1.geometric) ed.geometric)
    (g := GeometricMorphism.comp ev.geometric (GeometricMorphism.comp e1.geometric ed.geometric))
    (h := GeometricMorphism.comp ev.geometric (RingedToposMorphism.id RW).geometric)
    (Functor.associator ev.geometric.L e1.geometric.L ed.geometric.L)
    (Functor.isoWhiskerLeft ev.geometric.L α1.toGeometricIso.alpha) RV
  have h2 := inverseImageTwoMorphismComparison_comp_app
    (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e2.geometric) ed.geometric)
    (g := GeometricMorphism.comp ev.geometric (GeometricMorphism.comp e2.geometric ed.geometric))
    (h := GeometricMorphism.comp ev.geometric (RingedToposMorphism.id RW).geometric)
    (Functor.associator ev.geometric.L e2.geometric.L ed.geometric.L)
    (Functor.isoWhiskerLeft ev.geometric.L α2.toGeometricIso.alpha) RV
  have h3 := inverseImageTwoMorphismComparison_comp_app
    (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e1.geometric) ed.geometric)
    (g := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e2.geometric) ed.geometric)
    (h := GeometricMorphism.comp ev.geometric (RingedToposMorphism.id RW).geometric)
    (Functor.isoWhiskerRight β.toGeometricIso.alpha ed.geometric.L)
    (Functor.associator ev.geometric.L e2.geometric.L ed.geometric.L ≪≫
      Functor.isoWhiskerLeft ev.geometric.L α2.toGeometricIso.alpha) RV
  have h4 := congrArg (fun x => (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage
    (f := GeometricMorphism.comp (GeometricMorphism.comp ev.geometric e1.geometric) ed.geometric)
    (g := GeometricMorphism.comp ev.geometric (RingedToposMorphism.id RW).geometric)
    x)).hom.app RV) hα
  exact h1.trans (h4.trans (h3.symm.trans (congrArg (_ ≫ ·) h2.symm)))

end HodgeAtoms.Stack
