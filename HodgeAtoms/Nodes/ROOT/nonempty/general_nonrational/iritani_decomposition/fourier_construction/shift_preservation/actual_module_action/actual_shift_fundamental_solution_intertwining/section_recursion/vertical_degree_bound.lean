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
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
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

theorem verticalExceptionalDegreeBound {W B : Scheme} (p : W ⟶ B)
    {D : B.IdealSheafData} {E : W.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hE : E.IsEffectiveCartier) (hle : D.comap p ≤ E)
    (C : Scheme) [C.Over S] [C.IsCurveOver ℂ] (i : C ⟶ W)
    (hout : ∃ c : C, p (i c) ∉ D.support) :
    ((InvertibleSheaf.pullback i).obj hE.toInvertibleSheaf.dual).eulerDegree ℂ ≤
    ((InvertibleSheaf.pullback i).obj
      ((InvertibleSheaf.pullback p).obj hD.toInvertibleSheaf.dual)).eulerDegree ℂ := by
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
  obtain ⟨c, hc⟩ := hout
  have hd : (i ≫ p) (genericPoint C) ∉ D.support := fun h =>
    hc (((genericPoint_specializes c).map (i ≫ p).continuous).mem_closed D.support.isClosed h)
  have he : i (genericPoint C) ∉ E.support := by
    intro h
    have h' := Scheme.IdealSheafData.support_antitone hle h
    rw [Scheme.IdealSheafData.support_comap] at h'
    exact hd h'
  let A := D.comap (i ≫ p)
  let B' := E.comap i
  have hA : A.IsEffectiveCartier := hD.comap_of_isIntegral _ hd
  have hB : B'.IsEffectiveCartier := hE.comap_of_isIntegral _ he
  have h : A ≤ B' := by
    unfold A
    rw [Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ hle
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_inv, hE.pullback_mk_toInvertibleSheaf hB,
    ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hD.pullback_mk_toInvertibleSheaf hA]
  have : IsFinite (A.subschemeι ≫ C ↘ Spec (.of ℂ)) := hA.isFinite_subschemeι_comp
  have : IsFinite (B'.subschemeι ≫ C ↘ Spec (.of ℂ)) := hB.isFinite_subschemeι_comp
  rw [hA.eulerDegree_inv_mk_toInvertibleSheaf ℂ A default,
    hB.eulerDegree_inv_mk_toInvertibleSheaf ℂ B' default]
  apply Int.ofNat_le.mpr
  let p := C ↘ Spec (.of ℂ)
  let j := Scheme.IdealSheafData.inclusion h
  have hj : j ≫ A.subschemeι ≫ p = B'.subschemeι ≫ p := by
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ A.subschemeι) := by
      rw [Scheme.IdealSheafData.inclusion_subschemeι]; infer_instance
    exact IsClosedImmersion.of_comp j A.subschemeι
  have : IsAffine A.subscheme := isAffine_of_isAffineHom (A.subschemeι ≫ p)
  have : IsAffine B'.subscheme := isAffine_of_isAffineHom (B'.subschemeι ≫ p)
  have hsurj : Function.Surjective j.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  let : Algebra ℂ Γ(A.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (A.subschemeι ≫ p).appTop).hom.toAlgebra
  let : Algebra ℂ Γ(B'.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (B'.subschemeι ≫ p).appTop).hom.toAlgebra
  have hAalg : algebraMap ℂ Γ(A.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (A.subschemeι ≫ p).appTop).hom := rfl
  have hBalg : algebraMap ℂ Γ(B'.subscheme, ⊤) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (B'.subschemeι ≫ p).appTop).hom := rfl
  have : Module.Finite ℂ Γ(A.subscheme, ⊤) := (A.subschemeι ≫ p).moduleFinite_appTop hAalg
  rw [Scheme.Hom.finrank_eq_finrank_of_field _ hAalg,
    Scheme.Hom.finrank_eq_finrank_of_field _ hBalg]
  let φ : Γ(A.subscheme, ⊤) →ₐ[ℂ] Γ(B'.subscheme, ⊤) :=
    { j.appTop.hom with
      commutes' := fun c => by
        change j.appTop.hom (algebraMap ℂ Γ(A.subscheme, ⊤) c) = _
        rw [hAalg, hBalg, ← hj, Scheme.Hom.comp_appTop j]
        rfl }
  exact φ.toLinearMap.finrank_le_finrank_of_surjective hsurj

end HodgeAtoms
