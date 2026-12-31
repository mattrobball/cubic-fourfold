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

/-- The relative Novikov-degree hypothesis: for each fixed effective class δ, any two section
classes of `-β + ord q - ord δ - ord t` have Novikov degrees differing by exactly the difference
of the ordinary Novikov degrees of the corresponding `q` and `t`. This implies the constant-shift
hypothesis `hdeg` required by `masterSeidelCorrespondence_existsUnique_of_support`. -/
theorem masterSeidel_degree_of_difference
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (hpair : letI := masterTargetMulAction g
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
          novikovCurveDegree E.variety ε - novikovCurveDegree E.variety ε' =
            homologicalNovikovDegree (masterEquivariantTarget X I) q -
              homologicalNovikovDegree (masterEquivariantTarget X I) t -
                (homologicalNovikovDegree (masterEquivariantTarget X I) q' -
                  homologicalNovikovDegree (masterEquivariantTarget X I) t')) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (δ : ↥(projectiveEffectiveCurveHomology
        (masterEquivariantTarget X I).over)),
      ∃ c : ℤ, ∀ (q t : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over))
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            novikovCurveDegree E.variety ε =
              c + homologicalNovikovDegree (masterEquivariantTarget X I) q -
                homologicalNovikovDegree (masterEquivariantTarget X I) t := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  intro δ
  by_cases hsec : ∃ (q : ↥(projectiveEffectiveCurveHomology
      (masterEquivariantTarget X I).over))
      (t : ↥(projectiveEffectiveCurveHomology
        (masterEquivariantTarget X I).over))
      (ε : effectiveNumericalCurveClasses E.variety.structureMap),
      E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
        masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)
  · obtain ⟨q₀, t₀, ε₀, hε₀⟩ := hsec
    refine ⟨novikovCurveDegree E.variety ε₀ -
        homologicalNovikovDegree (masterEquivariantTarget X I) q₀ +
        homologicalNovikovDegree (masterEquivariantTarget X I) t₀, ?_⟩
    intro q t ε hε
    have h := hpair δ q t ε q₀ t₀ ε₀ hε hε₀
    omega
  · refine ⟨0, ?_⟩
    intro q t ε hε
    exact absurd ⟨q, t, ε, hε⟩ hsec

end HodgeAtoms
