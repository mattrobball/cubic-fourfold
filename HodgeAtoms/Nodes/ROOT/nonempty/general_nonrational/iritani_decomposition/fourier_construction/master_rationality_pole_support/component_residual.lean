module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

/-- The image of any map from a Noetherian scheme gives an effective
numerical one-cycle, since all its residue-degree multiplicities are
nonnegative. -/
theorem numericalCurveClassOfMap_mem_effective {A C : Scheme.{0}}
    (p : A ⟶ Spec (.of ℂ)) [IsProper p] [IsNoetherian C] (f : C ⟶ A) :
    numericalCurveClassOfMap p f ∈ effectiveNumericalCurveClasses p := by
  let : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace p
  have hz (y : A) : 0 ≤ (imageCycle f).1 y := by
    rw [imageCycle_apply]
    apply finsum_nonneg
    intro x
    apply finsum_nonneg
    intro hx
    positivity
  rw [numericalCurveClassOfMap_mk, effectiveNumericalCurveClasses_eq,
    effectiveNumericalCurveClassesOverField_def, curveCycle_mk_decomp p _ hz]
  refine AddSubmonoid.sum_mem _ fun x _ => AddSubmonoid.nsmul_mem _ ?_ _
  apply AddSubmonoid.subset_closure
  exact ⟨⟨x.1, TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, x.2, rfl⟩⟩, rfl⟩

/-- Removing a chosen component of a normalized stable map leaves an
effective numerical degree, including when the component is contracted. -/
theorem stableMap_normalized_component_residual
    (Y : SmoothProjectiveComplexVariety) (d : effectiveNumericalCurveClasses Y.structureMap)
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
    ∀ (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
      β ∈ representedStableMapHomologyClasses Y.over d →
      ∀ {V : Type} [Fintype V] (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) S) ⟶ Y.over)),
      stableMapPointNormalizedFactorization ℂ Y.over n F.toStableMap.obj V g →
      ∀ v : V, ∃ e : effectiveNumericalCurveClasses Y.structureMap,
        d.val = numericalCurveClassOfMap Y.structureMap (g v).left + e.val := by
  classical
  intro S
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  let : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  let : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) S)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) S) }
  intro F hβ V inst g hfac v
  let z := fun j => numericalCurveClassOfMap Y.structureMap (g j).left
  have he : ∑ j ∈ Finset.univ.erase v, z j ∈ effectiveNumericalCurveClasses Y.structureMap :=
    AddSubmonoid.sum_mem _ fun j _ => numericalCurveClassOfMap_mem_effective _ _
  refine ⟨⟨_, he⟩, ?_⟩
  change d.val = z v + ∑ j ∈ Finset.univ.erase v, z j
  rw [Finset.add_sum_erase _ z (Finset.mem_univ v)]
  let π := QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
    (oneCyclePairing Y.structureMap L).ker)
  have hπ : π (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = d.val :=
    quotient_mk_markedMapPointImageCycle_eq Y d F hβ
  have hcycle := markedMapPointImageCycle_eq_sum_imageCycle Y.over F.toStableMap.obj g hfac
  refine hπ.symm.trans ((congrArg π hcycle).trans ?_)
  refine (map_sum π (fun j => imageCycle (g j).left) Finset.univ).trans ?_
  exact Finset.sum_congr rfl fun j _ =>
    (numericalCurveClassOfMap_mk Y.structureMap (g j).left).symm

end HodgeAtoms
