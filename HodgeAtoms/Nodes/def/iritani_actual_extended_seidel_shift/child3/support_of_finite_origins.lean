module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion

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

/-- If the contributing section classes of `β` have origins in a finite set `B` of equivariant
numerical curve classes with the same cocharacter as `β`, then all of them lie in one translate
of the ordinary curve classes by a single common origin. -/
theorem masterSeidel_support_of_finite_origins
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (B : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Finset (EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over))
    (hB : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ σ ∈ B, masterCocharacterHom X I r hr hcodim g σ =
        masterSeidelCocharacter X I r hr hcodim g β)
    (hsec : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (q δ t : ↥(projectiveEffectiveCurveHomology
            (masterEquivariantTarget X I).over))
          (ε : effectiveNumericalCurveClasses E.variety.structureMap),
          E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            ∃ σ ∈ B, ∃ d : ↥(projectiveEffectiveCurveHomology
                (masterEquivariantTarget X I).over),
              -β + masterOrdinaryCurveClass X I g q -
                masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t =
              σ + masterOrdinaryCurveClass X I g d) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ σ : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
      ∀ (q δ t : ↥(projectiveEffectiveCurveHomology
            (masterEquivariantTarget X I).over))
          (ε : effectiveNumericalCurveClasses E.variety.structureMap),
          E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            ∃ d' : ↥(projectiveEffectiveCurveHomology
                (masterEquivariantTarget X I).over),
              -β + masterOrdinaryCurveClass X I g q -
                masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t =
              σ + masterOrdinaryCurveClass X I g d' := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let ord := masterOrdinaryCurveClass X I g
  have hdiff : ∀ σ : EquivariantNumericalCurveGroup W.over, σ ∈ B →
      ∃ a b : M, β + σ = ord a - ord b := by
    intro σ hσ
    refine masterOrdinaryCurveClass_diff_of_cocharacter_zero X I r hr hcodim g (β + σ) ?_
    rw [← masterCocharacterHom_apply X I r hr hcodim g (β + σ),
      map_add, hB σ hσ, masterSeidelCocharacter_eq X I r hr hcodim g β,
      ← masterCocharacterHom_apply X I r hr hcodim g β]
    exact add_neg_cancel _
  let a : EquivariantNumericalCurveGroup W.over → M := fun σ =>
    if h : σ ∈ B then Classical.choose (hdiff σ h) else 0
  let b : EquivariantNumericalCurveGroup W.over → M := fun σ =>
    if h : σ ∈ B then Classical.choose (Classical.choose_spec (hdiff σ h)) else 0
  have hab : ∀ (σ : EquivariantNumericalCurveGroup W.over) (h : σ ∈ B),
      β + σ = ord (a σ) - ord (b σ) := by
    intro σ h
    have ha : a σ = Classical.choose (hdiff σ h) := by
      simp [a, h]
    have hb : b σ = Classical.choose (Classical.choose_spec (hdiff σ h)) := by
      simp [b, h]
    rw [ha, hb]
    exact Classical.choose_spec (Classical.choose_spec (hdiff σ h))
  refine ⟨-β - ord (B.sum b), ?_⟩
  intro q δ t ε hε
  obtain ⟨σ, hσB, d, hd⟩ := hsec q δ t ε hε
  refine ⟨d + a σ + (B.erase σ).sum b, ?_⟩
  have hsum : ord (B.sum b) = ord (b σ) + ord ((B.erase σ).sum b) := by
    rw [← Finset.add_sum_erase B b hσB, map_add]
  have hsplit : ord (d + a σ + (B.erase σ).sum b)
      = ord d + ord (a σ) + ord ((B.erase σ).sum b) := by
    rw [map_add, map_add]
  have hσeq : σ = ord (a σ) - ord (b σ) - β := by
    have := hab σ hσB
    rw [← this]
    abel
  rw [hd, hsplit, hsum]
  conv_lhs => rw [hσeq]
  abel

end HodgeAtoms
