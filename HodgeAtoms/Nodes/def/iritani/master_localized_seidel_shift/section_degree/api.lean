module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.character.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj
namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The section degree differs from the ordinary degree by a single integer
for each generator and each fixed offset, including the inverse normalization. -/
theorem masterSeidel_novikovCurveDegree_sub_eq_const (b : ℤ) (hb : b = 1 ∨ b = -1) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let W := masterEquivariantTarget X I
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β := masterCocharacterClass X I r hr hcodim g b
    let ordinary (q : effectiveNumericalCurveClasses W.structureMap) : EquivariantNumericalCurveGroup W.over :=
      coordinates.symm ((MasterCurveCoordinate.finAddEquiv _).symm
        ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g) q).val)
    let E := masterSeidelVariety X I r hr hcodim g β
    ∀ shift : EquivariantNumericalCurveGroup W.over, ∃ c : ℤ,
      ∀ q ε, E.IsSectionClass ε (-β + ordinary q - shift) →
        novikovCurveDegree E.variety ε = c + novikovCurveDegree W q := by
  let _ := masterTargetModObj g
  let _ := masterTargetMulAction g
  let _ := masterTarget_continuousSMul g
  intro W coordinates β ordinary E shift
  have hk : masterSeidelCocharacter X I r hr hcodim g β = -b := by
    rw [masterSeidelCocharacter_eq]
    dsimp only [β, masterCocharacterClass]
    rw [AddEquiv.apply_symm_apply, masterCocharacter_mk]
  obtain ⟨χ, hsec, hord⟩ := E.exists_novikov_character (by rw [hk]; omega)
    (masterTarget_action_coordinates g) (masterEquivariantNumericalPairing X.over I r hr hcodim g)
  have hq (q : effectiveNumericalCurveClasses W.structureMap) :
      (novikovCurveDegree W q : ℂ) = 2 * χ (ordinary q) := by
    obtain ⟨z, hz⟩ := integralToNumericalCurveClass_surjective W.over q.val q.property
    have he : masterOrdinaryCurveClass X I g z = ordinary q := by
      apply coordinates.injective
      dsimp only [ordinary]
      rw [AddEquiv.apply_symm_apply]
      have eq : (⟨integralToNumericalCurveClass W.over z,
          integralToNumericalCurveClass_mem_effective W.over z⟩ :
            effectiveNumericalCurveClasses W.structureMap) = q := Subtype.ext hz
      have h := masterOrdinaryCurveClass_coords X I r hr hcodim g z
      rw [eq] at h
      exact h
    rw [← he, masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass]
    exact hord q z hz
  have hdeg (q : effectiveNumericalCurveClasses W.structureMap) (ε)
      (h : E.IsSectionClass ε (-β + ordinary q - shift)) :
      (novikovCurveDegree E.variety ε : ℂ) - (novikovCurveDegree W q : ℂ) =
        2 * (χ (-β) - χ shift) := by
    rw [hsec _ _ h, hq, map_sub, map_add]
    ring
  by_cases h : ∃ q ε, E.IsSectionClass ε (-β + ordinary q - shift)
  · obtain ⟨q₀, ε₀, h₀⟩ := h
    refine ⟨novikovCurveDegree E.variety ε₀ - novikovCurveDegree W q₀, fun q ε hε => ?_⟩
    apply sub_eq_iff_eq_add.mp
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_sub, Int.cast_sub, hdeg q ε hε, hdeg q₀ ε₀ h₀]
  · exact ⟨0, fun q ε hε => (h ⟨q, ε, hε⟩).elim⟩

end HodgeAtoms
