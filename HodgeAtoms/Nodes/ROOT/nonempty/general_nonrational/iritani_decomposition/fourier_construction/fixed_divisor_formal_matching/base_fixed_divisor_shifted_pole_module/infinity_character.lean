module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.coordinate_character
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The infinity weight character takes nonnegative integral values on effective curves. -/
theorem master_infinity_character_nat
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterBlowup X.over I
    letI : IsProjective W.hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint W) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ (ω : AmpleRealDivisorClass W.left)
      (u : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2),
      let weight := DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 u
      (ρ weight).1 = 0 → (ρ weight).2 = (ρ (borelLambda (ComplexPoint W) ℂ)).2 →
      ∃ n : effectiveNumericalCurveClasses W.hom →+ ℕ, ∀ d,
        equivariantDegreeTwoCharacter (masterEquivariantTarget X I) u d = (n d : ℂ) := by
  intro W
  let : IsProjective W.hom := (masterBlowupStableMapTarget X I).2.2
  let : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint W) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W) := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  intro ρ ω u weight hX hZT
  let hi := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp)
  let hc := masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  let hs := masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp)
  unfold ρ weight at hX hZT
  simp only [masterBorelRestriction_apply] at hX hZT
  have hp := masterNumericalCharacter_components X.over I r hr hcodim g hi hc hs u
    0 1 1 0 0 (by
      rw [zero_smul]
      apply DirectSum.of_injective (β := fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) k : Type)) 2
      rw [map_zero]
      exact (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap g.infinityComponent) hi 2 u).symm.trans hX) (by
      simp only [map_zero, zero_add, one_smul]
      exact (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap g.centerComponent) hc 2 u).symm.trans ((congrArg Prod.fst hZT).trans
          (borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.centerComponent) hc))) (by
      simp only [map_zero, zero_add, one_smul]
      exact (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap g.special) hs 2 u).symm.trans ((congrArg Prod.snd hZT).trans
          (borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.special) hs)))
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ g
  let j := lat.1.2.1.comp (masterBlowupCurveEquiv X.over I).toAddMonoidHom
  let a (d : effectiveNumericalCurveClasses W.hom) := (j d.val).2 0
  have ha (d) : 0 ≤ a d := by
    have ω' : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp := by
      rw [← masterBlowup_left]
      exact ω
    apply masterQW_infinityDegree_nonneg X I r hr hcodim g ω' 0 (j d.val)
    rw [(equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).2]
    exact ⟨_, masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
  let n : effectiveNumericalCurveClasses W.hom →+ ℕ := {
    toFun := fun d => (a d).toNat
    map_zero' := by
      change ((j 0).2 0).toNat = 0
      rw [map_zero]
      rfl
    map_add' := by
      intro d e
      have he : a (d + e) = a d + a e := by
        change (j (d.val + e.val)).2 0 = _
        rw [map_add]
        rfl
      rw [he, Int.toNat_add (ha d) (ha e)]
  }
  refine ⟨n, fun d => ?_⟩
  rw [master_equivariant_character_of_coordinate X I r hr hcodim g u d]
  refine (hp (j d.val)).trans ?_
  have hz : (j d.val).2 2 = 0 :=
    (equivariantCurveLattice_lambda_directions ℂ X.over I r hr hcodim _ g).2 _
  rw [hz, Int.cast_zero, sub_zero, sub_self, one_mul, zero_mul, one_mul, add_zero, add_zero]
  change (a d : ℂ) = ((a d).toNat : ℂ)
  exact_mod_cast (Int.toNat_of_nonneg (ha d)).symm

end HodgeAtoms
