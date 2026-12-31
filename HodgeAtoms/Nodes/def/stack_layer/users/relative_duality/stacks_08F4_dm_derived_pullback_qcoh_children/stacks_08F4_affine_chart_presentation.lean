module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import StacksFrontier.AlgebraicGeometry.Spaces.InverseImageLocalPresentations
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_homology_transport
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_derived_qc
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.quasicoherent_transport

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- On a pair of affine etale charts `U = (U0, u)` over `X` and `V = (V0, v)` over `Y` with a
section of the section-pair presheaf of `g : Y ⟶ X` over `U` (a pair `(f, η)` with
`f : V0 ⟶ U0` and an invertible modification `η : u ∘ h_f ⇒ g ∘ v`), every cohomology sheaf
`H^i(Lg^* K)` of the derived pullback of a complex `K` with quasi-coherent cohomology has a
global presentation over `V`. -/
@[blueprint "stacks_08F4_affine_chart_presentation"]
theorem stacks08F4AffineChartPresentation
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hK : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj K))
    (i : ℤ) :
    Nonempty (((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (c := ComplexShape.up ℤ) i).obj
      ((Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).obj K)).over V).Presentation := by
  haveI := HasDerivedCategory.standard (SheafOfModules.{u + 1}
    ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))
  haveI : (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).Additive :=
    { map_add := by intros; rfl }
  haveI : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V) :=
    (sliceModuleRestriction_exact _ V).1.1
  haveI : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V) :=
    (sliceModuleRestriction_exact _ V).1.2
  obtain ⟨eB⟩ := stacks08F4SliceHomologyTransport g hX hY U hU V hV s K i
  have hqcDer := stacks08F4SliceDerivedQc g hX hY U hU V hV s K hK i
  have hqcF' := (SheafOfModules.isQuasicoherent
    ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)).prop_of_iso
      eB.symm hqcDer
  have hqcF : _ := hqcF'
  let eθ : (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V ≅
      (structureSheaf Y.toSchPseudofunctor).over V :=
    ((Over.forget V).sheafPushforwardContinuous RingCat.{u + 1} _ _).mapIso (structureSheafComparison Y)
  have transport {R S : Sheaf ((etaleTopology Y.toSchPseudofunctor).over V) RingCat.{u + 1}} (i : R ≅ S)
      (N : SheafOfModules.{u + 1} S) (hN : N.IsQuasicoherent) :
      ((SheafOfModules.restrictScalars i.hom).obj N).IsQuasicoherent := by
    obtain ⟨⟨q⟩⟩ := hN
    have restricted : SheafOfModules.QuasicoherentData.{u + 1, u + 1, u + 1, u + 1}
        ((SheafOfModules.restrictScalars i.hom).obj N) := by
      refine { I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }
      intro a
      let U := q.X a
      let iU : R.over U ≅ S.over U :=
        ((Over.forget U).sheafPushforwardContinuous RingCat _ _).mapIso i
      let E : SheafOfModules.{u + 1} (S.over U) ≌ SheafOfModules.{u + 1} (R.over U) :=
        sheafRestrictEquiv iU
      letI : E.functor.IsEquivalence := E.isEquivalence_functor
      have η : SheafOfModules.unit (R.over U) ≅ E.functor.obj (SheafOfModules.unit (S.over U)) := by
        let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over U))
          (S := R.over U) (R := S.over U) iU.hom
        refine (SheafOfModules.fullyFaithfulForget _).preimageIso
          (PresheafOfModules.isoMk
            (fun V => (ModuleCat.restrictScalarsIsoOfEquiv (ringEquivAt ((sheafToPresheaf _ RingCat).mapIso iU) V)).symm) ?_)
        intro V W g
        exact f.val.naturality g
      exact (q.presentation a).map E.functor η
    exact restricted.isQuasicoherent
  have hqcF'' := transport eθ.symm _ hqcF
  obtain ⟨p⟩ := affineSlice_qcoh_presentation Y hY V hV _ hqcF''
  have p2 := Stacks.SheafOfModules.presentationRestrictScalars eθ p
  haveI : IsIso (sheafOfModules_restrictScalarsCancel eθ
      ((((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
        (c := ComplexShape.up ℤ) i).obj
        ((Sheaf.ringedToposTotalLeftPullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)).obj K)).over V))) :=
    sheafOfModules_restrictScalarsCancel_isIso eθ _
  exact ⟨p2.ofIsIso (sheafOfModules_restrictScalarsCancel eθ _)⟩

end HodgeAtoms.Stack
