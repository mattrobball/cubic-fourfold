module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The affine-character hypothesis: there is a complex additive character `χ` of the
equivariant numerical curve group of the master target and a constant `c : ℂ` such that
every section class has Novikov degree `c + 2 χ sec`, and every ordinary class has
homological Novikov degree `2 χ (masterOrdinaryCurveClass X I g q)`. Under this hypothesis,
for two numerical section classes over `-β + ord(q) - ord(δ) - ord(t)` and
`-β + ord(q') - ord(δ) - ord(t')`, the difference of Novikov degrees equals the difference
of the ordinary homological degree increments of `q` over `t` and `q'` over `t'`. No
restriction on the cocharacter is needed. -/
theorem masterSeidel_degree_of_affine_character
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I)) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (δ : ↥(projectiveEffectiveCurveHomology
        (masterEquivariantTarget X I).over))
      (q t : ↥(projectiveEffectiveCurveHomology
        (masterEquivariantTarget X I).over))
      (ε : effectiveNumericalCurveClasses E.variety.structureMap)
      (q' t' : ↥(projectiveEffectiveCurveHomology
        (masterEquivariantTarget X I).over))
      (ε' : effectiveNumericalCurveClasses E.variety.structureMap),
      E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
        masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
      E.IsSectionClass ε' (-β + masterOrdinaryCurveClass X I g q' -
        masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t') →
      (∃ χ : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over →+ ℂ,
        ∃ c : ℂ,
          (∀ (ε₀ : effectiveNumericalCurveClasses E.variety.structureMap)
            (sec : EquivariantNumericalCurveGroup
              (masterEquivariantTarget X I).over),
            E.IsSectionClass ε₀ sec →
              ((novikovCurveDegree E.variety ε₀ : ℤ) : ℂ) = c + 2 * χ sec) ∧
          ∀ (q₀ : ↥(projectiveEffectiveCurveHomology
              (masterEquivariantTarget X I).over)),
            ((homologicalNovikovDegree (masterEquivariantTarget X I) q₀ : ℤ) : ℂ) =
              2 * χ (masterOrdinaryCurveClass X I g q₀)) →
        novikovCurveDegree E.variety ε - novikovCurveDegree E.variety ε' =
          homologicalNovikovDegree (masterEquivariantTarget X I) q -
            homologicalNovikovDegree (masterEquivariantTarget X I) t -
              (homologicalNovikovDegree (masterEquivariantTarget X I) q' -
                homologicalNovikovDegree (masterEquivariantTarget X I) t') := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro δ q t ε q' t' ε' hε hε' hχ
  obtain ⟨χ, c, hsec, hord⟩ := hχ
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [hsec ε _ hε, hsec ε' _ hε', hord q, hord t, hord q', hord t']
  have hsub : (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) -
        (-β + masterOrdinaryCurveClass X I g q' -
          masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t')
        = (masterOrdinaryCurveClass X I g q - masterOrdinaryCurveClass X I g t) -
          (masterOrdinaryCurveClass X I g q' - masterOrdinaryCurveClass X I g t') := by
    abel
  have hkey : χ (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) -
          χ (-β + masterOrdinaryCurveClass X I g q' -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t')
        = χ (masterOrdinaryCurveClass X I g q) - χ (masterOrdinaryCurveClass X I g t) -
          (χ (masterOrdinaryCurveClass X I g q') -
            χ (masterOrdinaryCurveClass X I g t')) := by
    rw [← map_sub, hsub, map_sub, map_sub, map_sub]
  have e : c + 2 * χ (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) -
          (c + 2 * χ (-β + masterOrdinaryCurveClass X I g q' -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t'))
        = 2 * (χ (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) -
          χ (-β + masterOrdinaryCurveClass X I g q' -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t')) := by
    ring
  rw [e, hkey]
  ring

end HodgeAtoms

