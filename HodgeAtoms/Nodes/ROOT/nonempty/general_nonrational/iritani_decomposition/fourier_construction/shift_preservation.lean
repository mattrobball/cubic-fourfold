module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.finite_product_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The signed fixed-locus formulas and finite cancellation for the rational
shift on the master blowup. After conjugation by the actual fundamental
solution, the positive shift and the inverse shift multiplied by `x`
preserve the polynomial-loop lattice. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation"]
theorem iritaniShiftPreservation
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (degree : {a : ℕ // 0 < a} → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let W := masterEquivariantTarget X I
    let D := effectiveNumericalCurveClasses W.structureMap
    let weight := (ampleCurveEnergy W.structureMap ω).comp (effectiveNumericalCurveClasses W.structureMap).subtype
    let incl := rationalBulkLatticeInclusion (ComplexPoint W.over) D (novikovCurveDegree W) weight degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
      masterBlowup_left X.over I ▸ ω
    (∀ k cutoff : ℤ, (h : -cutoff ≤ min 0 k ∧ -cutoff ≤ min 0 (-k)) →
      MasterNormalChernFiniteProductCancellationSpec X.over I r hr hcodim g k cutoff h) ∧
    (∀ k (f : localizedRationalGiventalSpace X.over I r hr hcodim g ωBl),
      letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
      letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
        complexPoint_continuousSMul (masterBlowup X.over I)
      MasterPureCocharacterFixedRestrictionsSpec X.over I r hr hcodim g ωBl k f
        (iritaniGiventalShift X.over I r hr hcodim g ωBl
          ((masterCurveCoordinates X.over I r hr hcodim g).symm
            (MasterCurveCoordinate.mk 0 0 0 k)) f).val) ∧
    (∀ f, P 1 (incl f) ∈ Set.range incl ∧ P (-1) (incl f) ∈ Set.range incl) := by
  have hgeneric : ∀ z : I.subscheme, Order.coheight z = 0 →
      Order.coheight (I.subschemeι z) = (r : ℕ∞) := by
    intro z hz
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hm0 : m = 0 := by exact_mod_cast hm.trans hz
    rw [← hmr, hm0, Nat.zero_add]
  exact ⟨fun k cutoff h =>
      masterNormalChernFiniteProductCancellation X.over I r hr hcodim g k cutoff h,
    fun k f => masterPureCocharacterFixedRestrictions X.over I r hr hcodim g _ k f,
    (iritaniActualModuleAction X I r hr hgeneric g ω degree bulk hbulk).2.2.2⟩

end HodgeAtoms
