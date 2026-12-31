module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe u
attribute [local instance] _root_.Child1
local notation "Ringed" a:arg => SimplicialSpaceEtaleSite.ringedToposMorphism a
  (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Transporting the absolute comparison equality for one presentation
across the presentation-independence equality gives the inverse
augmentation hom-equivalence applied to the other presentation's
normalized descent morphism as cotangent base change. -/
theorem chartAbsolute_counit_transport {P T : Scheme.{u}} {S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford (schemeStack P)) (hZ : IsDeligneMumford (schemeStack T))
    (hS : IsAlgebraicStack S)
    {k : P ⟶ T}
    {f : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (B : RelativeDmCotangentPresentation (schemeStackMap k))
    (A : RelativeDmCotangentPresentation f)
    (h : S.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (e : 𝟙 (schemeStack P).toSchPseudofunctor ≫ schemeStackMap k ≅ f ≫ h)
    (C : RelativeDmCotangentPresentation (schemeStackMap k))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))] :
    let idX := 𝟙 (schemeStack P).toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism (schemeStackMap k) hZ hX
    let φ := Ringed (presentationCechMap hX hS A)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX (stackIdentity_isRepresentable (schemeStack P)) A.source hX
    letI := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack P) hX.isAlgebraicStack A.source)
    ∀ (r : RingedToposMorphism (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS A.base)))
      (δ : RingedToposMorphism.Iso (g.comp ε) (r.comp φ)),
      ((dmCotangentPresentationIso hX hZ (schemeStackMap k) C).hom ≫
          (dmDerivedPullbackIdentityIso (schemeStack P) hX).inv.app _ ≫
          (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS (schemeStackMap k) f idX h e C A).val) =
        ringedToposCotangentAugmentationMate.{u+1} g φ r ε δ →
      ((dmCotangentPresentationIso hX hZ (schemeStackMap k) B).hom ≫
          (dmDerivedPullbackIdentityIso (schemeStack P) hX).inv.app _ ≫
          (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS (schemeStackMap k) f idX h e B A).val) =
        ((dmCotangentPresentationIso hX hZ (schemeStackMap k) C).hom ≫
          (dmDerivedPullbackIdentityIso (schemeStack P) hX).inv.app _ ≫
          (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS (schemeStackMap k) f idX h e C A).val) →
      ((derivedPullbackDirectImageAdjunction.{u+1} _ _ ε).derivedAdj.homEquiv _ _).symm
          ((dmCotangentPresentationIso hX hZ (schemeStackMap k) B).hom ≫
            (dmDerivedPullbackIdentityIso (schemeStack P) hX).inv.app _ ≫
            (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS (schemeStackMap k) f idX h e B A).val) =
      ringedToposCotangentBaseChange.{u+1} g φ r ε δ := by
  intro idX g φ ε r δ hm hchange
  exact (congrArg _ (hchange.trans hm)).trans (by
    rw [ringedToposCotangentAugmentationMate_def]
    exact Equiv.symm_apply_apply _ _)


end HodgeAtoms.Stack
