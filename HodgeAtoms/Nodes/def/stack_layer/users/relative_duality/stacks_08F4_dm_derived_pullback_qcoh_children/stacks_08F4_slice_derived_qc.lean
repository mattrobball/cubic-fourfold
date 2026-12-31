module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_comparison_iso
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_scheme_transports
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_homology_transport
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u w

/-- The derived restriction of `Lg^* K` to the slice over an affine chart `V`
with a lift to an affine chart `U` over `g` has quasi-coherent homology in
every degree. -/
@[blueprint "stacks_08F4_slice_derived_qc"]
theorem stacks08F4SliceDerivedQc
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{w} (SheafOfModules.{u + 1}
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))]
    [(SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).Additive]
    [Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    [Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    (K : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hK : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj K))
    (i : ℤ) :
    SheafOfModules.isQuasicoherent
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1}
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))
        (c := ComplexShape.up ℤ) i).obj
        ((SheafOfModules.overFunctor.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).mapDerivedCategory.obj
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY)).obj K))) := by
  haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)) :=
    inferInstance
  haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) :=
    inferInstance
  haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))) :=
    inferInstance
  haveI : (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).Additive :=
    { map_add := by intros; rfl }
  haveI : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
    (sliceModuleRestriction_exact _ U).1.1
  haveI : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) :=
    (sliceModuleRestriction_exact _ U).1.2
  have hU0 := hU
  have hV0 := hV
  obtain ⟨AU, hAU, ⟨eU⟩⟩ := hU0
  obtain ⟨AV, hAV, ⟨eV⟩⟩ := hV0
  haveI := hAU
  haveI := hAV
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack AU).toSchPseudofunctor))) :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory AU
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack AV).toSchPseudofunctor))) :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory AV
  let phi : AV ⟶ AU :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage (eV.inv ≫ s.1 ≫ eU.hom)
  have hphi : eV.hom ≫ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map phi =
      s.1 ≫ eU.hom := by
    rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_preimage]
    simp
  obtain ⟨rEt, rFl, eEt, eFl, tEt, tFl, chartMap, ψ, square, tauU, tauV, hChart,
    hRingEt, hRingFl, hSecEt, hSecFl, hSecEq, -, -, hModPull, hTauU, hTauV, hHomIso⟩ :=
    stacks08F4SliceComparisonIso g hX hY U hU V hV s
  obtain ⟨ΘU, ΘV, hΘU, hΘV, hCompat⟩ := stacks08F4SliceSchemeTransports
    g hX hY U V s rEt rFl eEt eFl tEt tFl chartMap ψ square
    hRingEt hRingFl hSecEt hSecFl hSecEq hChart hModPull AU AV eU eV phi hphi
  obtain ⟨compatIso⟩ := hCompat
  set E0 := tauU.functor.obj
    ((SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapDerivedCategory.obj K) with hE0def
  have hRestU : ∀ j : ℤ, SheafOfModules.isQuasicoherent
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
        ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)) j).obj
        ((SheafOfModules.overFunctor.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U).mapDerivedCategory.obj K)) := by
    intro j
    obtain ⟨e1, -⟩ := homology_mapDerivedCategory
      (SheafOfModules.overFunctor.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) j
    refine (SheafOfModules.isQuasicoherent ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)).prop_of_iso (e1.app _).symm ?_
    exact sliceRestriction_isQuasicoherent _ (hK j) U
  have hE0 := fun j => (hTauU _ j).mp (hRestU j)
  have hΘE0 := fun j => (hΘU _ j).mp (hE0 j)
  have hQphi := fun j =>
    (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiQcPullbacks phi).2 (ΘU.functor.obj E0) hΘE0 j
  have hLm : ∀ j : ℤ, SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V))) j).obj
        ((Sheaf.ringedToposTotalLeftPullback
          ((structureSheafCommRing X.toSchPseudofunctor).over U)
          ((structureSheafCommRing Y.toSchPseudofunctor).over V) ψ).obj E0)) := by
    intro j
    refine (hΘV _ j).mpr ?_
    exact (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack AV).toSchPseudofunctor))).prop_of_iso
      ((DerivedCategory.homologyFunctor _ j).mapIso (compatIso.app _).symm) (hQphi j)
  exact (SheafOfModules.isQuasicoherent ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V)).prop_of_iso (hHomIso K i).some.symm (hLm i)

end HodgeAtoms.Stack
