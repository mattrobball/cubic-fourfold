module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_square
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable {k : ℤ} {Y Z : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    [MulAction ℂˣ (ComplexPoint Z.over)] [ContinuousSMul ℂˣ (ComplexPoint Z.over)]

/-- The torus acts on the points of a Seidel variety through the Seidel space. -/
theorem SeidelVariety.smul_points (E : SeidelVariety k Y) (t : Bool → ℂˣ)
    (z : SeidelSpace k (ComplexPoint Y.over)) :
    letI := E.pointsAction
    t • E.points z = E.points (t • z) :=
  congrArg (fun z => E.points (t • z)) (E.points.symm_apply_apply z)

/-- A map of Seidel varieties induced by an equivariant map of the fibres is equivariant. -/
theorem SeidelVariety.map_smul_points (E : SeidelVariety k Y) (E₀ : SeidelVariety k Z)
    (g : ComplexPoint Y.over → ComplexPoint Z.over) (hg : ∀ (t : ℂˣ) y, g (t • y) = t • g y)
    (fc : ComplexPoint E.variety.over → ComplexPoint E₀.variety.over)
    (hfc : ∀ v y, fc (E.points (seidelMk k v y)) = E₀.points (seidelMk k v (g y)))
    (t : Bool → ℂˣ) (x : ComplexPoint E.variety.over) :
    letI := E.pointsAction
    letI := E₀.pointsAction
    fc (t • x) = t • fc x := by
  let := E.pointsAction
  let := E₀.pointsAction
  obtain ⟨z, rfl⟩ := E.points.surjective x
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep z
  have h : fc (t • E.points (seidelMk k v y)) = t • fc (E.points (seidelMk k v y)) := by
    rw [E.smul_points, seidelSpaceAction_mk, hfc, hfc, E₀.smul_points, seidelSpaceAction_mk, hg]
  exact h

/-- The inclusion of the fibre over zero in a Seidel variety is equivariant. -/
theorem SeidelVariety.fibreZero_smul (E : SeidelVariety k Y)
    (jc : ComplexPoint Y.over → ComplexPoint E.variety.over)
    (hj : ∀ y, jc y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (t : Bool → ℂˣ) (y : ComplexPoint Y.over) :
    letI := E.pointsAction
    letI := seidelFibreAction 0 (ComplexPoint Y.over)
    jc (t • y) = t • jc y := by
  refine (hj _).trans (Eq.trans ?_ (congrArg (fun z => E.pointsAction.smul t z) (hj y).symm))
  exact (congrArg E.points (seidelFibreZero_equivariant k _ t y)).trans (E.smul_points t _).symm

/-- The class pushed forward from the fibre over zero is the pullback of the class of zero, times
any extension of the class. -/
theorem SeidelVariety.classes_gysinZero_restrict (E : SeidelVariety k Y) (E₀ : SeidelVariety k Z)
    (g : C(ComplexPoint Y.over, ComplexPoint Z.over)) (hg : ∀ (t : ℂˣ) y, g (t • y) = t • g y)
    (fc : C(ComplexPoint E.variety.over, ComplexPoint E₀.variety.over))
    (hfc : ∀ v y, fc (E.points (seidelMk k v y)) = E₀.points (seidelMk k v (g y)))
    (α : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := E₀.pointsAction
    letI := E₀.pointsAction_continuousSMul
    E.classes (seidelGysinZero k _ (seidelRestrictZero k _ α)) =
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id fc
        (E.map_smul_points E₀ g hg fc hfc) (E₀.classes (seidelGysinZero k _ 1)) *
        E.classes α := by
  let := E.pointsAction
  have := E.pointsAction_continuousSMul
  let := E₀.pointsAction
  have := E₀.pointsAction_continuousSMul
  have := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  have := seidelSpaceAction_continuousSMul k (ComplexPoint Z.over)
  have hfT := E.map_smul_points E₀ g hg fc hfc
  let q : C(SeidelSpace k (ComplexPoint Y.over), SeidelSpace k (ComplexPoint Z.over)) :=
    ⟨fun z => E₀.points.symm (fc (E.points z)),
      E₀.points.symm.continuous.comp (fc.continuous.comp E.points.continuous)⟩
  have hq : ∀ (t : Bool → ℂˣ) z, q (t • z) = t • q z := fun t z =>
    (congrArg (fun x => E₀.points.symm (fc x)) (E.smul_points t z).symm).trans
      ((congrArg E₀.points.symm (hfT t _)).trans (E₀.points.symm_apply_apply _))
  have hqm : ∀ v y, q (seidelMk k v y) = seidelMk k v (g y) := fun v y =>
    (congrArg E₀.points.symm (hfc v y)).trans (E₀.points.symm_apply_apply _)
  let m : C(ComplexPoint E.variety.over, SeidelSpace k (ComplexPoint Z.over)) :=
    ⟨fun x => E₀.points.symm (fc x), E₀.points.symm.continuous.comp fc.continuous⟩
  have hm : ∀ (t : Bool → ℂˣ) x, m (t • x) = t • m x := fun t x =>
    (congrArg E₀.points.symm (hfT t x)).trans (E₀.points.symm_apply_apply _)
  have e : E.classes (seidelGysinZero k _ 1) =
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id fc hfT
        (E₀.classes (seidelGysinZero k _ 1)) := by
    refine (congrArg E.classes (seidelGysinZero_pullback_one g hg q hq hqm).symm).trans ?_
    refine (E.classes_apply _).trans ?_
    refine (torusBorelPullback_factor _ _ q hq m hm (fun x =>
      congrArg (fun x => E₀.points.symm (fc x)) (E.points.apply_symm_apply x)) _).trans ?_
    refine Eq.trans ?_ (congrArg _ (E₀.classes_apply _).symm)
    exact (torusBorelPullback_factor fc hfT _ _ m hm (fun _ => rfl) _).symm
  exact (congrArg E.classes (seidelGysinZero_restrict k _ α)).trans
    ((map_mul E.classes _ _).trans (congrArg (· * _) e))

/-- Restriction of the classes of a Seidel variety to the fibre over zero is the restriction of
classes of the Seidel space. -/
theorem SeidelVariety.pullback_fibreZero_classes (E : SeidelVariety k Y)
    (jc : C(ComplexPoint Y.over, ComplexPoint E.variety.over))
    (hj : ∀ y, jc y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := seidelFibreAction 0 (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id jc (E.fibreZero_smul jc hj)
      (E.classes x) = seidelRestrictZero k (ComplexPoint Y.over) x := by
  let := E.pointsAction
  have := E.pointsAction_continuousSMul
  let := seidelFibreAction 0 (ComplexPoint Y.over)
  have := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  have := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  rw [SeidelVariety.classes_apply, seidelRestrictZero_eq]
  exact torusBorelPullback_factor jc (E.fibreZero_smul jc hj) _ _ _ _ (fun y =>
    (congrArg E.points.symm (hj y)).trans (E.points.symm_apply_apply _)) x

/-- The fibre over zero of a Seidel variety is the fibre over zero of its projection to the Seidel
variety of a point. -/
theorem SeidelVariety.isPullback_fibreZero (E : SeidelVariety k Y) (E₀ : SeidelVariety k Z)
    (c : ComplexPoint Z.over) (hc : ∀ t : ℂˣ, t • c = c)
    (f : E.variety.over ⟶ E₀.variety.over) [Smooth f.left]
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) = E₀.points (seidelMk k v c))
    (j : Y.over ⟶ E.variety.over) [IsClosedImmersion j.left]
    (hj : ∀ y, Point.map j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) :
    IsPullback j.left Y.structureMap f.left
      (E₀.points (seidelFibreZero k (ComplexPoint Z.over) c)).left := by
  refine isPullback_of_smooth_fibre_points E.variety Y E₀.variety f j _ fun x => ?_
  obtain ⟨z, rfl⟩ := E.points.surjective x
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep z
  refine Iff.trans (Eq.congr_left (hf v y)) ⟨fun h => ?_, fun ⟨y', h⟩ => ?_⟩
  · have h := E₀.points.injective h
    rw [seidelFibreZero_apply, seidelMk_eq_seidelMk_iff] at h
    obtain ⟨s, rfl, -⟩ := h
    refine ⟨(s ^ k : ℂˣ)⁻¹ • y, (hj _).trans (congrArg E.points ?_)⟩
    refine Eq.trans ?_ (?_ : seidelMk k (s • seidelZeroVector) y = _)
    · rw [seidelFibreZero_apply, seidelMk_eq_seidelMk_iff]
      exact ⟨s⁻¹, inv_smul_smul _ _, by rw [inv_zpow]⟩
    · rfl
  · have h := (E.points.injective ((hj y').symm.trans h)).symm
    replace h : seidelMk k v y = _ := h
    rw [seidelFibreZero_apply, seidelMk_eq_seidelMk_iff] at h
    obtain ⟨s, hs, -⟩ := h
    refine congrArg E₀.points ?_
    rw [seidelFibreZero_apply, seidelMk_eq_seidelMk_iff]
    exact ⟨s, hs, hc _⟩

end HodgeAtoms
