module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.ringedToposChartSliceFactorizationSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_geometric_lift
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_derived_ring_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_ringed_upgrade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry Limits
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

universe u wv wu

/-- The forward map `h_V ⟶ g_et⁻¹ h_U` of sheafified representables determined by a section
pair `s = (f, η)` over `V` of the section-pair presheaf of `g` at `U`. The inverse image along
`g_et = f_u` (with `u` the section-pair functor) is the Yoneda left Kan extension of the
section-pair functor; the canonical map from the section-pair sheaf `P_{g,U}` to
`g_et⁻¹(a(h_U))` is the inverse of the Yoneda-extension isomorphism at `U`, followed by the image
of the lifted-Yoneda comparison and of the sheafification unit at `h_U`. The image of `s` under
it is a section of `g_et⁻¹(a(h_U))` over `V`, and the forward map is its Yoneda morphism
`h_V ⟶ g_et⁻¹(a(h_U))` transposed along sheafification. -/
noncomputable def sectionPairForwardMap {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g U hX hY).obj (op V)) :
    (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V) ⟶
      (inducedEtaleRingedToposMorphism g hX hY).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj U)) :=
  ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv
      (yoneda.obj V) _).symm (yonedaEquiv.symm
    ((@inverse_image_sheafified_representable
        (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) _ _
        (etaleTopology X.toSchPseudofunctor) (etaleTopology Y.toSchPseudofunctor)
        (sectionPairFunctor g hX hY)
        (etaleSite_hasPullbacks X.toSchPseudofunctor)
        (sectionPairFunctor_preservesPullbacks g hX hY)
        (sectionPairCoveringForFu g hX hY) U).inv.hom.app (op V) s))

/-- The slice comparison for a section pair `s = (f, η)`: the forward map of
sheafified representables `h_V ⟶ Lg^* h_U` determined by `s` induces, by the slice
universal property, a ringed-topos morphism `ψ` from the slice over `V` to the slice
over `U` lying over `g` and carrying the tautological section at `U` to that at `V`
by that forward map; module pullback along `ψ` therefore carries restriction to `U`
to restriction to `V` of pullback along `g`, and the homology of the derived
restriction of `Lg^* K` to the slice over `V` is the homology of the derived pullback
along `ψ` of the transported derived restriction of `K`. -/
@[blueprint "stacks_08F4_slice_comparison_iso"]
theorem stacks08F4SliceComparisonIso
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{wv} (SheafOfModules.{u + 1}
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))]
    [HasDerivedCategory.{wu} (SheafOfModules.{u + 1}
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U)))]
    [(SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).Additive]
    [Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    [Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    [(SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).Additive]
    [Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)]
    [Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)]
    :
    ∃ (rEt : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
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
      (tauU : DerivedCategory.{wu} (SheafOfModules.{u + 1}
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)) ≌
        DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))))
      (tauV : DerivedCategory.{wv} (SheafOfModules.{u + 1}
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)) ≌
        DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V)))),
    chartMap = sectionPairForwardMap g hX hY U V s ∧
    ((underlyingInverseImageIdentification rEt.geometric).hom.app
        (structureSheafCommRing X.toSchPseudofunctor) ≫
      (sheafCompose ((etaleTopology X.toSchPseudofunctor).over U)
        (forget CommRingCat.{u + 1})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor))) ∧
    ((underlyingInverseImageIdentification rFl.geometric).hom.app
        (structureSheafCommRing Y.toSchPseudofunctor) ≫
      (sheafCompose ((etaleTopology Y.toSchPseudofunctor).over V)
        (forget CommRingCat.{u + 1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing Y.toSchPseudofunctor))) ∧
    (∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
          (yoneda.obj U)).app (op B.left) B.hom) ∧
    (∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).hom.app (op B)) x =
        ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).unit.app
          (yoneda.obj V)).app (op B.left) B.hom) ∧
    (ψ.geometric.L.map tEt ≫
        square.toGeometricIso.alpha.hom.app
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj U)) =
      terminal.from _ ≫ tFl ≫ rFl.geometric.L.map chartMap) ∧
    Nonempty (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        ((structureSheafCommRing X.toSchPseudofunctor).over U) rEt ≅
      SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ∧
    Nonempty (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        ((structureSheafCommRing Y.toSchPseudofunctor).over V) rFl ≅
      SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V) ∧
    Nonempty ((SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
      (Sheaf.modulePullback ((structureSheafCommRing X.toSchPseudofunctor).over U)
        ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ) ≅
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)) ⋙
      (SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)) ∧
    (∀ (E : DerivedCategory.{wu} (SheafOfModules.{u + 1}
        ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)))
      (j : ℤ),
      SheafOfModules.isQuasicoherent
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)) j).obj E) ↔
        SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))) j).obj
            (tauU.functor.obj E))) ∧
    (∀ (E : DerivedCategory.{wv} (SheafOfModules.{u + 1}
        ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)))
      (j : ℤ),
      SheafOfModules.isQuasicoherent
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)) j).obj E) ↔
        SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) j).obj
            (tauV.functor.obj E))) ∧
    (∀ (K : DerivedCategory (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
      (i : ℤ),
      Nonempty (((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)) i).obj
          ((SheafOfModules.overFunctor.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).mapDerivedCategory.obj
            ((Sheaf.ringedToposTotalLeftPullback
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hY)).obj K))) ≅
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) i).obj
          ((Sheaf.ringedToposTotalLeftPullback
            ((structureSheafCommRing X.toSchPseudofunctor).over U)
            ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ).obj
            (tauU.functor.obj
              ((SheafOfModules.overFunctor.{u + 1}
                (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapDerivedCategory.obj K))))) ) := by
  obtain ⟨rEt, eEt, tEt, hRingEt, htEt, ⟨hModEt⟩⟩ :=
    sliceProjectionRingedMorphism (structureSheafCommRing X.toSchPseudofunctor) U
  obtain ⟨rFl, eFl, tFl, hRingFl, htFl, ⟨hModFl⟩⟩ :=
    sliceProjectionRingedMorphism (structureSheafCommRing Y.toSchPseudofunctor) V
  -- The geometric slice morphism with its square and section law (Stacks 04IV).
  obtain ⟨ψGeom, sqG, hsec⟩ := stacks08F4SliceGeometricLift
    (inducedEtaleRingedToposMorphism g hX hY).geometric U V rEt.geometric rFl.geometric
    eEt eFl tEt htEt tFl htFl (sectionPairForwardMap g hX hY U V s)
  -- The ringed upgrade of that same square.
  obtain ⟨sliceStructureMap, hStruct⟩ := chartSliceRingedUpgrade
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hY) U V rEt rFl eEt eFl hRingEt hRingFl ψGeom sqG
  let ψ : Sheaf.RingedToposMorphism ((structureSheafCommRing X.toSchPseudofunctor).over U)
      ((structureSheafCommRing Y.toSchPseudofunctor).over V) :=
    ⟨ψGeom, sliceStructureMap⟩
  let square : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp rEt ψ)
      (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism g hX hY) rFl) :=
    ⟨sqG, hStruct⟩
  -- Module pullback along ψ after restriction to U is restriction to V after pullback along g.
  let hMod : SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U ⋙
        Sheaf.modulePullback ((structureSheafCommRing X.toSchPseudofunctor).over U)
          ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ ≅
      Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hY) ⋙
        SheafOfModules.overFunctor.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V :=
    Functor.isoWhiskerRight hModEt.symm _ ≪≫
    (Sheaf.modulePullbackCompIso rEt ψ).symm ≪≫
    Sheaf.modulePullbackTwoIso.{u + 1} square ≪≫
    Sheaf.modulePullbackCompIso (inducedEtaleRingedToposMorphism g hX hY) rFl ≪≫
    Functor.isoWhiskerLeft _ hModFl
  -- The derived comparisons for the two projections, fixed before `K` and `i`.
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  have := etaleSite_hasPullbacks Y.toSchPseudofunctor
  obtain ⟨bU⟩ := stacks08F4SliceDerivedProjectionComparison.{u + 1, wu}
    (structureSheafCommRing X.toSchPseudofunctor) U rEt hModEt
  obtain ⟨bV⟩ := stacks08F4SliceDerivedProjectionComparison.{u + 1, wv}
    (structureSheafCommRing Y.toSchPseudofunctor) V rFl hModFl
  let packU := stacks08F4SliceDerivedRingComparisonPack.{u + 1, wu}
    (structureSheafCommRing X.toSchPseudofunctor) U
  let packV := stacks08F4SliceDerivedRingComparisonPack.{u + 1, wv}
    (structureSheafCommRing Y.toSchPseudofunctor) V
  refine ⟨rEt, rFl, eEt, eFl, tEt, tFl, sectionPairForwardMap g hX hY U V s, ψ, square,
    packU.tau, packV.tau, rfl, hRingEt, hRingFl, htEt, htFl, hsec, ⟨hModEt⟩, ⟨hModFl⟩, ⟨hMod⟩,
    packU.qc, packV.qc, ?_⟩
  intro K i
  obtain ⟨hV⟩ := packV.homology i
  let HV := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) i
  exact ⟨(hV.app _).symm ≪≫ HV.mapIso (bV.app _) ≪≫
    HV.mapIso ((ringedToposDerivedPullbackSquareIso rEt rFl (inducedEtaleRingedToposMorphism g hX hY)
      ψ square).app K) ≪≫
    HV.mapIso ((Sheaf.ringedToposTotalLeftPullback _ _ ψ).mapIso (bU.app K).symm)⟩

end HodgeAtoms.Stack
