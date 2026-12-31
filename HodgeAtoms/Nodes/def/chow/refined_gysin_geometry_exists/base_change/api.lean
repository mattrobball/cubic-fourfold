module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_etale_square_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_eq_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The composition law for comparisons of realizations, for arbitrary functors: a comparison along a
composite which expands into the two square comparisons is the composite of the two comparisons. -/
private theorem comparison_assemble {M₀ M₁ M₂ C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category M₀] [Category M₁] [Category M₂] [Category C₀] [Category C₁] [Category C₂]
    [Category D₀] [Category D₁] [Category D₂]
    (L₀ : M₀ ⥤ C₀) (E₀ : C₀ ⥤ D₀) (L₁ : M₁ ⥤ C₁) (E₁ : C₁ ⥤ D₁) (L₂ : M₂ ⥤ C₂) (E₂ : C₂ ⥤ D₂)
    {pf : M₁ ⥤ M₀} {pg : M₂ ⥤ M₁} {pc : M₂ ⥤ M₀} {zf : C₁ ⥤ C₀} {zg : C₂ ⥤ C₁}
    {jf : D₁ ⥤ D₀} {jg : D₂ ⥤ D₁} {jc : D₂ ⥤ D₀}
    (nc : pc ⋙ L₀ ⋙ E₀ ≅ (L₂ ⋙ E₂) ⋙ jc)
    (nf : pf ⋙ L₀ ⋙ E₀ ≅ (L₁ ⋙ E₁) ⋙ jf)
    (ng : pg ⋙ L₁ ⋙ E₁ ≅ (L₂ ⋙ E₂) ⋙ jg)
    (κ : jc ≅ jg ⋙ jf) (ρ : pg ⋙ pf ≅ pc)
    (af : pf ⋙ L₀ ⟶ L₁ ⋙ zf) (ag : pg ⋙ L₁ ⟶ L₂ ⋙ zg)
    (sf : ∀ X : C₁, E₀.obj (zf.obj X) ⟶ jf.obj (E₁.obj X))
    (sg : ∀ X : C₂, E₁.obj (zg.obj X) ⟶ jg.obj (E₂.obj X))
    (hsf : ∀ {X Y : C₁} (φ : X ⟶ Y), E₀.map (zf.map φ) ≫ sf Y = sf X ≫ jf.map (E₁.map φ))
    (hf : ∀ M, nf.hom.app M = E₀.map (af.app M) ≫ sf (L₁.obj M))
    (hg : ∀ M, ng.hom.app M = E₁.map (ag.app M) ≫ sg (L₂.obj M)) (M : M₂)
    (hc : nc.hom.app M ≫ κ.hom.app (E₂.obj (L₂.obj M)) =
      E₀.map (L₀.map (ρ.inv.app M)) ≫ E₀.map (af.app (pg.obj M)) ≫
        E₀.map (zf.map (ag.app M)) ≫ sf (zg.obj (L₂.obj M)) ≫ jf.map (sg (L₂.obj M))) :
    nc.hom.app M = (L₀ ⋙ E₀).map (ρ.inv.app M) ≫ nf.hom.app (pg.obj M) ≫
      jf.map (ng.hom.app M) ≫ κ.inv.app ((L₂ ⋙ E₂).obj M) := by
  have h2 := hsf (ag.app M)
  have h5 : nc.hom.app M = (nc.hom.app M ≫ κ.hom.app (E₂.obj (L₂.obj M))) ≫
      κ.inv.app (E₂.obj (L₂.obj M)) := by
    rw [Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [h5, hc, hf, hg]
  simp only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.map_comp] at h2 ⊢
  rw [reassoc_of% h2]


open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- Composition law for the etale realization base-change comparison: the
comparison along a composite is the scheme pullback-composition isomorphism,
followed by the comparison along the first factor, the pullback along the
first factor of the comparison along the second, and the inverse
induced-etale composition identification. -/
theorem normalChartEtaleModulePullbackComparison_comp {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (M : T₂.Modules) :
    (normalChartEtaleModulePullbackComparison (f ≫ g)).hom.app M =
      (normalChartEtaleModule T₀).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (normalChartEtaleModulePullbackComparison f).hom.app
          ((Scheme.Modules.pullback g).obj M) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T₁)
            (schemeStack_isDeligneMumford T₀))).map
          ((normalChartEtaleModulePullbackComparison g).hom.app M) ≫
        (projectiveBundleInducedEtaleCompIso f g).inv.app
          ((normalChartEtaleModule T₂).obj M) := by
  classical
  obtain ⟨z⟩ := zariskiLiftedRingedToposMorphism_comp_iso_nonempty f g
  have hEq : inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) =
      inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) := by
    rw [schemeStackMap_comp_eq]
  have h := comparison_assemble (nativeZariskiModuleLift T₀)
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))
    (nativeZariskiModuleLift T₁)
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₁))
    (nativeZariskiModuleLift T₂)
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
    (pf := Scheme.Modules.pullback f) (pg := Scheme.Modules.pullback g)
    (pc := Scheme.Modules.pullback (f ≫ g))
    (zf := Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (zg := Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
    (jf := Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))
    (jg := Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)))
    (jc := Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism
      (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂)
      (schemeStack_isDeligneMumford T₀)))
    (normalChartEtaleModulePullbackComparison (f ≫ g))
    (normalChartEtaleModulePullbackComparison f) (normalChartEtaleModulePullbackComparison g)
    (projectiveBundleInducedEtaleCompIso f g) (Scheme.Modules.pullbackComp f g)
    (asIso (nativeZariskiLift_pullback f)).inv (asIso (nativeZariskiLift_pullback g)).inv
    (fun X => squareComparison (schemeEtaleZariskiRingedSquare f).choose X)
    (fun X => squareComparison (schemeEtaleZariskiRingedSquare g).choose X)
    (by
      intro X Y φ
      with_reducible exact squareComparison_naturality (schemeEtaleZariskiRingedSquare f).choose φ)
    (by
      intro M'
      with_reducible exact normalChartEtaleModulePullbackComparison_hom_app f M')
    (by
      intro M'
      with_reducible exact normalChartEtaleModulePullbackComparison_hom_app g M') M
    (by with_reducible exact normalChartEtaleModulePullbackComparison_expand f g M z hEq)
  with_reducible exact h

end HodgeAtoms.Stack
