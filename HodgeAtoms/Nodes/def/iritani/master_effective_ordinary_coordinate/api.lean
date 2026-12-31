module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
import all HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The underlying lattice coordinate of the ordinary coordinate of an effective
numerical curve class of the master blowup is the equivariant curve lattice
coordinate of its blowup curve class. -/
theorem masterEffectiveOrdinaryCoordinate_val [hW : IsProper (masterBlowup X.over I).hom] (q : D[X, I]) :
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val =
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I q.val) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  have hcoord : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 :=
    (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1
  have h2 : ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
      (masterBlowupCurveEquiv X.over I q.val)).2 2 = 0 := by
    rw [hcoord]
    have happ := blowupCurveCoordinateHomomorphism_apply ℂ X.over I r hr hcodim _ g
      (masterBlowupCurveEquiv X.over I q.val)
    rw [happ]
    simp
  unfold masterEffectiveOrdinaryCoordinate
  dsimp only
  rw [AddEquiv.apply_symm_apply, MasterCurveCoordinate.finAddEquiv_apply]
  dsimp only [masterOrdinaryInclusion]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · exact h2.symm

/-- The ordinary coordinate of a sum of effective classes is the sum of the coordinates. -/
theorem masterEffectiveOrdinaryCoordinate_add (q₁ q₂ : D[X, I]) :
    masterEffectiveOrdinaryCoordinate X I r hr hcodim g (q₁ + q₂) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q₁ +
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q₂ := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  apply Subtype.ext
  show (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (q₁ + q₂)).val =
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q₁).val +
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q₂).val
  rw [masterEffectiveOrdinaryCoordinate_val, masterEffectiveOrdinaryCoordinate_val,
    masterEffectiveOrdinaryCoordinate_val]
  rw [show (q₁ + q₂).val = q₁.val + q₂.val from rfl]
  exact (congrArg _
    (map_add (masterBlowupCurveEquiv X.over I) q₁.val q₂.val)).trans (map_add _ _ _)

/-- An ordinary coordinate lies in the effective curve monoid `Q_W` exactly when it is the
coordinate of an effective class of the master blowup. -/
theorem masterEffectiveOrdinaryCoordinate_mem_range_iff
    (s : masterOrdinaryCoordinateSubgroup N₁[X.over]) :
    let QW := (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1
    s.val ∈ QW ↔
      ∃ q : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = s := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
        (Spec (CommRingCat.of ℂ)))).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have hQ : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 =
      (effectiveNumericalCurveClasses ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of ℂ)))).hom)).map
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 :=
    (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).2
  dsimp only []
  constructor
  · intro hs
    rw [hQ] at hs
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hs
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
    apply Subtype.ext
    rw [masterEffectiveOrdinaryCoordinate_val]
    change (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I ((masterBlowupCurveEquiv X.over I).symm δ)) = s.val
    rw [AddEquiv.apply_symm_apply, hδeq]
  · rintro ⟨q, rfl⟩
    rw [hQ, masterEffectiveOrdinaryCoordinate_val]
    exact AddSubmonoid.mem_map.mpr
      ⟨masterBlowupCurveEquiv X.over I q.val,
        masterBlowupCurveEquiv_mem_effective X.over I q.2, rfl⟩

/-- The ordinary coordinate of an effective class determines the class. -/
theorem masterEffectiveOrdinaryCoordinate_injective :
    Function.Injective (masterEffectiveOrdinaryCoordinate X I r hr hcodim g) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  intro a b hab
  apply Subtype.ext
  apply (masterBlowupCurveEquiv X.over I).injective
  have hval := congrArg Subtype.val hab
  rw [masterEffectiveOrdinaryCoordinate_val, masterEffectiveOrdinaryCoordinate_val] at hval
  exact HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr hcodim _ g hval

end HodgeAtoms
