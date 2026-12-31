module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.module_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.direct_image_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_module_values

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
  (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
  {D : Type (u + 1)} [Category.{u + 1} D] {K : GrothendieckTopology D}
  {T : Sheaf K CommRingCat.{u + 1}}
  (φ : Sheaf.RingedToposMorphism ((structureSheafCommRing X.toSchPseudofunctor).over Z) T)
  {I : Type u} [Category.{u} I]
  (Q : I ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
  (B : I → D) (b : ∀ {i j : I}, (i ⟶ j) → (B i ⟶ B j))

/-- Sections on the chart of the direct image of a module along a morphism to the slice, over a
family of étale objects of the chart, computed by a comparison for sheaves of sets: additive,
natural in the module, compatible with restriction and with scalars. -/
theorem exists_sliceModules_indexedSections
    (σ : ∀ i, φ.geometric.R ⋙ sheafToPresheaf _ (Type (u + 1)) ⋙
        (evaluation _ _).obj (op ((sliceChartFunctor hX Z).obj (Q.obj i))) ≅
      sheafToPresheaf K (Type (u + 1)) ⋙ (evaluation _ _).obj (op (B i)))
    (hσ : ∀ {i j : I} (t : i ⟶ j) (N : Sheaf K (Type (u + 1)))
      (x : (φ.geometric.R.obj N).obj.obj (op ((sliceChartFunctor hX Z).obj (Q.obj j)))),
      (σ i).hom.app N ((φ.geometric.R.obj N).obj.map ((sliceChartFunctor hX Z).map (Q.map t)).op x) =
        N.obj.map (b t).op ((σ j).hom.app N x)) :
    ∃ f : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf T)) (i : I),
        ((normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage φ).obj M)).val.obj
          (op (Q.obj i)) ≃+ M.val.obj (op (B i)),
      (∀ {M M' : SheafOfModules.{u + 1} (ringCatSheaf T)} (ψ : M ⟶ M') (i : I)
        (x : ((normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage φ).obj M)).val.obj
          (op (Q.obj i))),
        f M' i (((normalChartSliceModules hX Z).map ((Sheaf.moduleDirectImage φ).map ψ)).val.app
          (op (Q.obj i)) x) = ψ.val.app (op (B i)) (f M i x)) ∧
      (∀ (M : SheafOfModules.{u + 1} (ringCatSheaf T)) {i j : I} (t : i ⟶ j)
        (x : ((normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage φ).obj M)).val.obj
          (op (Q.obj j))),
        f M i (((normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage φ).obj M)).val.map
          (Q.map t).op x) = M.val.map (b t).op (f M j x)) ∧
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf T)) (i : I)
        (r : (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor).obj.obj (op (Q.obj i)))
        (s : T.obj.obj (op (B i)))
        (_ : (σ i).hom.app ((sheafCompose K (forget CommRingCat.{u + 1})).obj T)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv _ T
            φ.structureMap).hom.app (op ((sliceChartFunctor hX Z).obj (Q.obj i)))).hom
              ((normalChartSliceStructureIso hX Z).inv.hom.app (op (Q.obj i)) r)) = s)
        (x : ((normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage φ).obj M)).val.obj
          (op (Q.obj i))),
        f M i ((show (ringCatSheaf (structureSheafCommRing
            (ofAlgSpace Z.V).toSchPseudofunctor)).obj.obj (op (Q.obj i)) from r) • x) =
          (show (ringCatSheaf T).obj.obj (op (B i)) from s) • f M i x := by
  obtain ⟨e, he, hr, hs⟩ := exists_normalChartSliceModules_sections hX Z
  let g : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf T)) (i : I),
      ((Sheaf.moduleDirectImage φ).obj M).val.obj (op ((sliceChartFunctor hX Z).obj (Q.obj i))) ≃
        M.val.obj (op (B i)) := fun M i => ((σ i).app _).toEquiv
  have hg : ∀ M i x y, g M i (x + y) = g M i x + g M i y := fun M i x y =>
    moduleDirectImage_sectionIso_add φ (σ i) M (g M i) (fun _ => rfl) x y
  refine ⟨fun M i => (e _ (Q.obj i)).trans (AddEquiv.mk' (g M i) (hg M i)), ?_, ?_, ?_⟩
  · intro M M' ψ i x
    refine (congrArg (g M' i) (he _ (Q.obj i) x)).trans ?_
    exact moduleDirectImage_sectionIso_natural φ (σ i) ψ _
  · intro M i j t x
    refine (congrArg (g M i) (hr _ (Q.map t) x)).trans ?_
    exact hσ t _ _
  · intro M i r s hrs x
    refine (congrArg (g M i) (hs _ (Q.obj i) r x)).trans ?_
    exact moduleDirectImage_sectionIso_smul φ (σ i) M _ s hrs (g M i) (fun _ => rfl) _

end HodgeAtoms.Stack
