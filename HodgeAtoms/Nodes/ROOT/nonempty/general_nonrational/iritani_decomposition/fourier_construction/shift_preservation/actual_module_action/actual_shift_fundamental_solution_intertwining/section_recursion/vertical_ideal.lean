module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.infinity_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_cartier
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import StacksFrontier.AlgebraicGeometry.Spaces.C1764Prereq.SchemeGlobalGeneration
import StacksFrontier.AlgebraicGeometry.Blowup.Colength.ModelTransportVanishing
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "P1" => ProjectiveSpace (Fin 2) S

theorem eulerDegree_comap_of_affine_image {W V : Scheme} (f : W ⟶ V)
    (J : V.IdealSheafData) (hE : (J.comap f).IsEffectiveCartier)
    (C : Scheme) [C.Over S] [C.IsCurveOver ℂ] (i : C ⟶ W)
    (U : V.Opens) (hU : IsAffineOpen U) (hu : ∀ c : C, f (i c) ∈ U) :
    ((InvertibleSheaf.pullback i).obj hE.toInvertibleSheaf.dual).eulerDegree ℂ ≤ 0 := by
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (C ↘ Spec (CommRingCat.of ℂ)) :=
    relativeDimensionLE_one_of_isCurveOver C
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_of_isProper ℂ C _ 0
  haveI : FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_of_isProper ℂ C _ 1
  letI : IsAffine U.toScheme := hU
  let a := U.toScheme.isoSpec
  let g := IsOpenImmersion.lift U.ι (i ≫ f) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨c, rfl⟩
    exact hu c)
  let t := g ≫ a.hom
  let j := a.inv ≫ U.ι
  have hj : t ≫ j = i ≫ f := by
    simp only [t, j, Category.assoc, Iso.hom_inv_id_assoc, g, IsOpenImmersion.lift_fac]
  let L := (InvertibleSheaf.pullback i).obj hE.toInvertibleSheaf
  have hgen : L.IsGloballyGenerated := by
    rw [InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections]
    obtain ⟨σ⟩ := Stacks.AlgebraicGeometry.C1764Prereq.isGeneratedByGlobalSections_of_isQuasicoherent_spec
      ((Scheme.Modules.pullback j).obj J.sheaf)
    obtain ⟨τ⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.nonempty_generatingSections_pullback t _ σ
    let e : (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback j).obj J.sheaf) ≅
        (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback f).obj J.sheaf) :=
      (Scheme.Modules.pullbackComp t j).app _ ≪≫
        eqToIso (by rw [hj]) ≪≫ ((Scheme.Modules.pullbackComp i f).app _).symm
    let q := e.hom ≫ (Scheme.Modules.pullback i).map (J.pullbackSheafHom f)
    have : Epi (J.pullbackSheafHom f) := J.epi_pullbackSheafHom f
    have hq : Epi q := by unfold q; infer_instance
    unfold L
    rw [InvertibleSheaf.pullback_obj_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact ⟨@SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _ τ q hq⟩
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen (genericPoint C)
  have hne : s ≠ 0 := by
    intro h
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_inv, LineBundleClass.eulerDegree_inv_of_isIntegral,
    LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
  exact neg_nonpos.mpr (InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ L s hne)

end HodgeAtoms
