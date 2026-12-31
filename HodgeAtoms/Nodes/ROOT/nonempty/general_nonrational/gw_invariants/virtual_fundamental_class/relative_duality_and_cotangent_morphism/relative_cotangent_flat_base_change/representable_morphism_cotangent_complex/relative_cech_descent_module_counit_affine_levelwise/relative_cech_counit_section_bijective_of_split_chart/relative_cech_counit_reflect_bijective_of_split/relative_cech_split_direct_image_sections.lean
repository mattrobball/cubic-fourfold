module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_split_join_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.total_site_split_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_module_direct_image_sections_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- Split-chart descent for direct image sections. At split-lift data over one étale
chart `W` of `X` (a degree-zero object `U` with lift `p`, a degree-one object `E` with
`d₀, d₁`, every lift of `W` factoring through `p`, `d₀^* p = d₁^* p`, `(d₀, d₁)` the kernel
pair of `p.liftedMap`, and a section `σ` of `p.liftedMap`), there are maps `ρ_K` from
sections of the direct image of `K` over `W` to identity-chart sections of `σ^*` of the
chart restriction of `K` at `U`, for all modules `K` on the total site, natural in `K`;
and `ρ_K` is bijective whenever `K` is cartesian along every face. -/
@[blueprint "relative_cech_split_direct_image_sections"]
theorem relativeCechSplitDirectImageSections {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (d₀ d₁ : E ⟶ U)
    (σ : W.V ⟶ U.obj.left)
    (hU : U.obj.right.unop.len = 0) (hE : E.obj.right.unop.len = 1)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (l : (relativeCechEtalePullbackRepresentable hS f hf a W).obj (op C)),
      ∃ k : C ⟶ U, (relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p = l)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p)
    (hpb : IsPullback d₀.hom.left d₁.hom.left p.liftedMap p.liftedMap)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    ∃ ρ : ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)),
        ↥(((moduleDirectImage (relativeCotangentAugmentation hS f hf a hX)).obj K).val.obj (op W)) →
          chartSections ((spaceModulePullback σ).obj
            ((SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))} (φ : K ⟶ K')
        (s : ↥(((moduleDirectImage (relativeCotangentAugmentation hS f hf a hX)).obj K).val.obj (op W))),
        ρ K' (((moduleDirectImage (relativeCotangentAugmentation hS f hf a hX)).map φ).val.app (op W) s) =
          ((spaceModulePullback σ).map ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ)).val.app
            (op (identityChart W.V)) (ρ K s)) ∧
      ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)),
        (∀ {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n), simplicialFaceCartesian φ K) →
          Function.Bijective (ρ K) := by
  have hg : (𝟙 U.obj.left) ≫ p.liftedMap = (p.liftedMap ≫ σ) ≫ p.liftedMap := by
    rw [Category.id_comp, Category.assoc, hσ, Category.comp_id]
  obtain ⟨ρ, hnat, hbij⟩ := totalSiteSplitDescent (D := CechDiagram X hS f hf a)
    (fun C => relativeCechEtaleLift hS f hf a C W)
    (fun r l => relativeCechEtaleLift.restrict hS f hf a r
      (relativeCechEtaleAugmentationNaturality hS f hf a r) l)
    (fun l => l.liftedMap)
    (fun r l => relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a l r)
    U E p d₀ d₁ σ hfac hedge (hpb.lift (𝟙 U.obj.left) (p.liftedMap ≫ σ) hg)
    (hpb.lift_fst _ _ _) (hpb.lift_snd _ _ _) hσ (relativeCechSplitJoinMaps hS f hf a W U p σ hσ)
  refine ⟨fun K s => ρ K (relativeCechModuleDirectImageSectionsEquiv hS f hf a hX K W s), ?_, ?_⟩
  · intro K K' φ s
    exact hnat φ _ _ (relativeCechModuleDirectImageSectionsEquiv_naturality hS f hf a hX φ W s U p)
  · intro K hK
    exact (hbij K hK).comp
      (relativeCechModuleDirectImageSectionsEquiv hS f hf a hX K W).bijective

end HodgeAtoms.Stack
