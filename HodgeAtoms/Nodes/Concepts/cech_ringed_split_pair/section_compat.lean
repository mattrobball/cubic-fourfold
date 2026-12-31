module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.section_comp_eq_of_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-!
# Two retractions with a common base map, compared on direct images
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Sheaf
  CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

/-- Let `t`, `e₁`, `e₂`, `d` be adjunctions with `x₁`, `x₂` maps from the composites of `d` with `e₁`
and `e₂` to the identity, and `y` a map between the composites of `e₁` and `e₂` with `t`. If the
conjugate maps on right adjoints are compatible, so are the maps on left adjoints. -/
private theorem whiskered_retraction_compat_of_conjugate
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {Lt : A ⥤ B} {Rt : B ⥤ A} (t : Lt ⊣ Rt)
    {L₁ L₂ : B ⥤ C} {R₁ R₂ : C ⥤ B} (e₁ : L₁ ⊣ R₁) (e₂ : L₂ ⊣ R₂)
    {Ld : C ⥤ B} {Rd : B ⥤ C} (d : Ld ⊣ Rd)
    (x₁ : L₁ ⋙ Ld ⟶ 𝟭 B) (x₂ : L₂ ⋙ Ld ⟶ 𝟭 B) (y : Lt ⋙ L₁ ⟶ Lt ⋙ L₂)
    (h : ∀ F, Rt.map ((conjugateEquiv Adjunction.id (e₁.comp d) x₁).app F) =
      Rt.map ((conjugateEquiv Adjunction.id (e₂.comp d) x₂).app F) ≫
        (conjugateEquiv (t.comp e₂) (t.comp e₁) y).app (Rd.obj F)) :
    (associator Lt L₁ Ld).hom ≫ whiskerLeft Lt x₁ =
      whiskerRight y Ld ≫ (associator Lt L₂ Ld).hom ≫ whiskerLeft Lt x₂ := by
  apply (conjugateEquiv (t.comp Adjunction.id) ((t.comp e₁).comp d)).injective
  have h₁ := conjugateEquiv_comp (t.comp Adjunction.id) (t.comp (e₁.comp d))
    ((t.comp e₁).comp d) (whiskerLeft Lt x₁) (associator Lt L₁ Ld).hom
  have h₂ := conjugateEquiv_comp (t.comp Adjunction.id) (t.comp (e₂.comp d))
    ((t.comp e₂).comp d) (whiskerLeft Lt x₂) (associator Lt L₂ Ld).hom
  have h₃ := conjugateEquiv_comp (t.comp Adjunction.id) ((t.comp e₂).comp d)
    ((t.comp e₁).comp d) ((associator Lt L₂ Ld).hom ≫ whiskerLeft Lt x₂) (whiskerRight y Ld)
  refine h₁.symm.trans (Eq.trans ?_ h₃)
  rw [← h₂, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_associator_hom, conjugateEquiv_associator_hom]
  ext F
  simpa using h F

universe w

variable {Cv Cd Cw : Type w} [Category.{w} Cv] [Category.{w} Cd] [Category.{w} Cw]
  {Jv : GrothendieckTopology Cv} {Jd : GrothendieckTopology Cd} {Jw : GrothendieckTopology Cw}
  {RV : Sheaf Jv CommRingCat.{w}} {RW : Sheaf Jw CommRingCat.{w}} {RD : Sheaf Jd CommRingCat.{w}}

/-- An invertible 2-morphism of geometric morphisms is conjugate, on inverse direct images, to its
inverse-image part. -/
private theorem conjugateEquiv_alpha_hom {f g : RingedToposMorphism RV RW}
    (a : RingedToposMorphism.Iso f g) :
    conjugateEquiv g.geometric.adj f.geometric.adj a.toGeometricIso.alpha.hom =
      a.toGeometricIso.beta.inv := by
  rw [Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso]
  rfl

/-- Let `e₁`, `e₂` be morphisms of ringed topoi which are retractions of `d`, and `v` a morphism such
that `v` composed with `e₁` and with `e₂` are isomorphic. If the comparisons on direct images are
compatible, then the structure map of `v` followed by the two sections of the structure maps of `e₁`
and `e₂` agree. -/
@[blueprint "ringed_retraction_sections_agree_of_direct_images"]
theorem structureSheafSection_comp_eq_of_directImages
    (v : RingedToposMorphism RV RW) (d : RingedToposMorphism RD RW)
    (e₁ e₂ : RingedToposMorphism RW RD)
    (α₁ : RingedToposMorphism.Iso (e₁.comp d) (RingedToposMorphism.id RW))
    (α₂ : RingedToposMorphism.Iso (e₂.comp d) (RingedToposMorphism.id RW))
    (β : RingedToposMorphism.Iso (v.comp e₁) (v.comp e₂))
    (h : ∀ F : Sheaf Jw (Type w),
      v.geometric.R.map (α₁.toGeometricIso.beta.inv.app F) =
        v.geometric.R.map (α₂.toGeometricIso.beta.inv.app F) ≫
          β.toGeometricIso.beta.inv.app (d.geometric.R.obj F)) :
    v.structureMap ≫ (structureSheafSectionOfRingedRetraction e₁ d α₁).1 =
      v.structureMap ≫ (structureSheafSectionOfRingedRetraction e₂ d α₂).1 := by
  refine structureSheafSection_comp_eq_of_compat v d e₁ e₂ α₁ α₂ β ?_
  apply RingedToposMorphism.Iso.eq_of_alpha_eq
  have ha : ∀ e : RingedToposMorphism RW RD,
      (RingedToposMorphism.associator v e d).toGeometricIso.alpha =
        Functor.associator v.geometric.L e.geometric.L d.geometric.L := fun e =>
    (geometricIsoFromInverseImage_projections
      (f := GeometricMorphism.comp (GeometricMorphism.comp v.geometric e.geometric) d.geometric)
      (g := GeometricMorphism.comp v.geometric (GeometricMorphism.comp e.geometric d.geometric))
      (Functor.associator v.geometric.L e.geometric.L d.geometric.L)).1
  simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposCompWhiskerSecondIso_alpha,
    ringedToposCompWhiskerFirstIso_alpha]
  rw [ha, ha]
  apply CategoryTheory.Iso.ext
  exact whiskered_retraction_compat_of_conjugate v.geometric.adj e₁.geometric.adj e₂.geometric.adj
    d.geometric.adj α₁.toGeometricIso.alpha.hom α₂.toGeometricIso.alpha.hom
    β.toGeometricIso.alpha.hom fun F =>
      (congrArg (fun m => v.geometric.R.map (NatTrans.app m F)) (conjugateEquiv_alpha_hom α₁)).trans
        ((h F).trans (congrArg₂ (fun m n => v.geometric.R.map (NatTrans.app m F) ≫
          NatTrans.app n (d.geometric.R.obj F)) (conjugateEquiv_alpha_hom α₂).symm
            (conjugateEquiv_alpha_hom β).symm))

end HodgeAtoms.Stack
