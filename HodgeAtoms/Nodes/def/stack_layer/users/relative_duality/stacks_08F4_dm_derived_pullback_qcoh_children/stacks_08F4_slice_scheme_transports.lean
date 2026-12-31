module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.ringedToposChartSliceFactorizationSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry Limits
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

universe u

/-- Transport from the slices over affine charts to the small étale sites of the
affine schemes below the charts, for the slice morphism induced by a section pair:
the resulting equivalences of derived categories preserve quasi-coherent homology
and intertwine the derived pullback along `ψ` with the étale derived pullback along
the corresponding morphism of schemes. -/
@[blueprint "stacks_08F4_slice_scheme_transports"]
theorem stacks08F4SliceSchemeTransports
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g U hX hY).obj (op V))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U)))]
    (rEt : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      ((structureSheafCommRing X.toSchPseudofunctor).over U))
    (rFl : Sheaf.RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor)
      ((structureSheafCommRing Y.toSchPseudofunctor).over V))
    (eEt : rEt.geometric.L ≅ (etaleTopology X.toSchPseudofunctor).overPullback (Type (u + 1)) U)
    (eFl : rFl.geometric.L ≅ (etaleTopology Y.toSchPseudofunctor).overPullback (Type (u + 1)) V)
    (tEt : ⊤_ (Sheaf ((etaleTopology X.toSchPseudofunctor).over U) (Type (u + 1))) ⟶
      rEt.geometric.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj U)))
    (tFl : ⊤_ (Sheaf ((etaleTopology Y.toSchPseudofunctor).over V) (Type (u + 1))) ⟶
      rFl.geometric.L.obj ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V)))
    (chartMap : (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V) ⟶
      (inducedEtaleRingedToposMorphism g hX hY).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj U)))
    (ψ : Sheaf.RingedToposMorphism ((structureSheafCommRing X.toSchPseudofunctor).over U)
      ((structureSheafCommRing Y.toSchPseudofunctor).over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt ψ)
      (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism g hX hY) rFl))
    (hRingEt : (underlyingInverseImageIdentification rEt.geometric).hom.app
        (structureSheafCommRing X.toSchPseudofunctor) ≫
      (sheafCompose ((etaleTopology X.toSchPseudofunctor).over U)
        (forget CommRingCat.{u + 1})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor)))
    (hRingFl : (underlyingInverseImageIdentification rFl.geometric).hom.app
        (structureSheafCommRing Y.toSchPseudofunctor) ≫
      (sheafCompose ((etaleTopology Y.toSchPseudofunctor).over V)
        (forget CommRingCat.{u + 1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing Y.toSchPseudofunctor)))
    (hSectionEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
          (yoneda.obj U)).app (op B.left) B.hom)
    (hSectionFl : ∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).hom.app (op B)) x =
        ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).unit.app
          (yoneda.obj V)).app (op B.left) B.hom)
    (hSectionEq : ψ.geometric.L.map tEt ≫
        square.toGeometricIso.alpha.hom.app
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj U)) =
      terminal.from _ ≫ tFl ≫ rFl.geometric.L.map chartMap)
    (hChart : chartMap = sectionPairForwardMap g hX hY U V s)
    (hModPull : Nonempty ((SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
      (Sheaf.modulePullback ((structureSheafCommRing X.toSchPseudofunctor).over U)
        ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ) ≅
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)) ⋙
      (SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)))
    (AU AV : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsAffine AU] [AlgebraicGeometry.IsAffine AV]
    (eU : U.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AU)
    (eV : V.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AV)
    (phi : AV ⟶ AU)
    (hphi : eV.hom ≫ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map phi = s.1 ≫ eU.hom)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack AU).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack AV).toSchPseudofunctor)))] :
    ∃ (ΘU : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))) ≌
      DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack AU).toSchPseudofunctor))))
    (ΘV : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) ≌
      DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack AV).toSchPseudofunctor)))),
    (∀ (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))))
      (j : ℤ),
      SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))) j).obj E) ↔
        SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing (schemeStack AU).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing (schemeStack AU).toSchPseudofunctor))) j).obj
            (ΘU.functor.obj E))) ∧
    (∀ (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))))
      (j : ℤ),
      SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) j).obj E) ↔
        SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing (schemeStack AV).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing (schemeStack AV).toSchPseudofunctor))) j).obj
            (ΘV.functor.obj E))) ∧
    Nonempty ((Sheaf.ringedToposTotalLeftPullback
        ((structureSheafCommRing X.toSchPseudofunctor).over U)
        ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ) ⋙ ΘV.functor ≅
      ΘU.functor ⋙ (Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing (schemeStack AU).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack AV).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap phi)
          (schemeStack_isDeligneMumford AU)
          (schemeStack_isDeligneMumford AV)))) := by
  obtain ⟨eU', eV', TU, TV, hUinv, hVinv, hU1, hU2, hU3, hU4, hU5, ⟨hLU⟩, hTUiso,
    hV1, hV2, hV3, hV4, hV5, ⟨hLV⟩, hTViso, -, -, ⟨squareIso⟩⟩ :=
    stacks08F4ChartSchemeStackTransport g hX hY U V s rEt rFl eEt eFl tEt tFl chartMap ψ
      square hRingEt hRingFl hSectionEt hSectionFl hSectionEq hChart AU AV eU eV phi hphi
  haveI := hUinv
  haveI := hVinv
  haveI := hU1
  haveI := hU2
  haveI := hU3
  haveI := hU4
  haveI := hU5
  haveI := hTUiso
  haveI := hV1
  haveI := hV2
  haveI := hV3
  haveI := hV4
  haveI := hV5
  haveI := hTViso
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack AU).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack AV).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  obtain ⟨ΘU, ⟨iU⟩, hQCU⟩ := stacks08F4RingedSiteEquivalence
    ((structureSheafCommRing X.toSchPseudofunctor).over U)
    (structureSheafCommRing (schemeStack AU).toSchPseudofunctor) eU' TU hLU
  obtain ⟨ΘV, ⟨iV⟩, hQCV⟩ := stacks08F4RingedSiteEquivalence
    ((structureSheafCommRing Y.toSchPseudofunctor).over V)
    (structureSheafCommRing (schemeStack AV).toSchPseudofunctor) eV' TV hLV
  exact ⟨ΘU, ΘV, hQCU, hQCV, ⟨Functor.isoWhiskerLeft _ iV ≪≫
    ringedToposDerivedPullbackSquareIso TU TV ψ
      (inducedEtaleRingedToposMorphism (schemeStackMap phi)
        (schemeStack_isDeligneMumford AU) (schemeStack_isDeligneMumford AV)) squareIso ≪≫
    Functor.isoWhiskerRight iU.symm _⟩⟩

end HodgeAtoms.Stack
