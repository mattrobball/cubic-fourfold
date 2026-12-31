module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.localize_coefficient
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.coefficient_rep
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.smul_left.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

/-- A single master coefficient is well defined for any integer translation and
any ordinary normalization class. -/
theorem masterLocalizedSeidelCoefficient_existsUnique
    (degree : Index → ℕ)
    (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
      (masterTarget_continuousSMul g) ℂ inferInstance)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (b : ℤ) (inverse : Bool) (z q : D[X, I]) (mb : BulkMonomial[degree]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let β := masterCocharacterClass X I r hr hcodim g b
    let ordinary (t : D[X, I]) : EquivariantNumericalCurveGroup W[X, I].over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
      ((MasterCurveCoordinate.finAddEquiv _).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t).val)
    let shift := if inverse then ordinary z else 0
    let k := masterSeidelCocharacter X I r hr hcodim g β
    ∃! K : L[X, I] →ₗ[ℂ] L[X, I],
      (∀ (c : HomogeneousParameterLocalization ℂ) v,
        K (c • v) = homogeneousParameterTranslationAlgEquiv ℂ b c • K v) ∧
      ∀ p, ∃ y, K (borelLoopToRational F[X, I] p) = borelLoopToRational F[X, I] y ∧
        ∀ a : SeidelFibreCohomology k F[X, I],
          seidelFibrePairing k W[X, I] (masterTarget_action_coordinates g)
            (seidelTransport k F[X, I] (seidelFibreFromLoop 0 F[X, I] y)) a =
          @seidelSectionCoefficient k W[X, I] (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterSeidelVariety X I r hr hcodim g β) bulk
            (fun j => decide (degree j % 2 = 1)) (-β + ordinary q - shift)
            (bulkIndexExponent mb) (seidelFibreFromLoop 0 F[X, I] p) a := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro β ordinary shift k
  let E := masterSeidelVariety X I r hr hcodim g β
  let π := masterCocharacterHom X I r hr hcodim g
  have hπ (t : D[X, I]) : π (ordinary t) = 0 := by
    dsimp only [π]
    rw [masterCocharacterHom_apply]
    dsimp only [ordinary]
    rw [AddEquiv.apply_symm_apply, MasterCurveCoordinate.finAddEquiv_symm_apply,
      masterCocharacter_mk]
    exact (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t).property
  have hshift : π shift = 0 := by
    dsimp only [shift]
    split
    · exact hπ z
    · exact map_zero π
  have hdiff : π (ordinary q - shift) = 0 := by rw [map_sub, hπ, hshift, sub_zero]
  obtain ⟨s, t, hst⟩ := masterOrdinaryCurveClass_diff_of_cocharacter_zero
    X I r hr hcodim g (ordinary q - shift)
    ((masterCocharacterHom_apply X I r hr hcodim g _).symm.trans hdiff)
  have hk : k = -b := by
    dsimp only [k]
    rw [masterSeidelCocharacter_eq]
    dsimp only [β, masterCocharacterClass]
    rw [AddEquiv.apply_symm_apply, masterCocharacter_mk]
  have hω : Nonempty (AmpleRealDivisorClass W[X, I].scheme) := by
    change Nonempty (AmpleRealDivisorClass (masterBlowup X.over I).left)
    rw [masterBlowup_left]
    exact (masterBlowup_exists_ample X.over I).2
  obtain ⟨ω⟩ := hω
  obtain ⟨G, hG⟩ := (masterSeidelCorrespondence_existsUnique X I r hr hcodim g β E
    ω degree bulk hbulk).exists
  have hcoeff := IsSeidelCorrespondence.coefficient_rep_add
    (masterTarget_action_coordinates g) E degree bulk
    (homologicalNovikovDegree W[X, I]) (homologicalAmpleEnergy W[X, I] ω)
    (masterNovikovEnergy_nonneg X I ω) (masterOrdinaryCurveClass X I g)
    (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g) β π
    (masterCocharacterHom_cast_eq X I r hr hcodim g)
    (by dsimp only [π]
        rw [masterCocharacterHom_apply]
        exact masterSeidelCocharacter_eq X I r hr hcodim g β) G hG s t mb
  have heq : -β + masterOrdinaryCurveClass X I g s - masterOrdinaryCurveClass X I g t =
      -β + ordinary q - shift := by rw [add_sub_assoc, ← hst, ← add_sub_assoc]
  rw [heq] at hcoeff
  let C := seidelSectionCoefficient E bulk (fun j => decide (degree j % 2 = 1))
    (-β + ordinary q - shift) (bulkIndexExponent mb)
  refine existsUnique_localizedSeidelCoefficient k b hk W[X, I]
    (masterTarget_action_coordinates g) (fun p => C (seidelFibreFromLoop 0 F[X, I] p))
    ?_ ?_ (fun p => hcoeff.1 (seidelFibreFromLoop 0 F[X, I] p))
  · intro x y a
    rw [map_add]
    exact hcoeff.2 _ _ a
  · intro f x a
    rw [Algebra.smul_def, map_mul, seidelFibreFromLoop_zero_parameterHom]
    exact seidelSectionCoefficient_smul_left E bulk (fun j => decide (degree j % 2 = 1))
      (-β + ordinary q - shift) (bulkIndexExponent mb) (seidelFibreFromLoop 0 F[X, I] x) a f

end HodgeAtoms
