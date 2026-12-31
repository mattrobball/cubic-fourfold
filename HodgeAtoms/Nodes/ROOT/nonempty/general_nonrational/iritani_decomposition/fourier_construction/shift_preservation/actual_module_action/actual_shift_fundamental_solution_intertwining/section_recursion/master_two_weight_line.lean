module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_kernel
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_time
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_ideal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "PL" => (Over.mk (ProjectiveSpace.toBase (Fin 2) S) : Over S)
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "D0" => (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
  Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- A point of the projective line lies in the standard zero chart exactly when its coordinate of
index zero is not zero. -/
theorem masterTwoWeight_line_mem_iff (v : CoordinateSpace 1) (hv : v ≠ 0) :
    (vectorToComplexPoint v hv).underlying ∈ (D0 : (PL).left.Opens) ↔ v 0 ≠ 0 := by
  constructor
  · intro h h0
    have h2 := chartIntegralProj_preimage_basicOpen (n := 1) v hv (MvPolynomial.X 0) zero_lt_one
      (MvPolynomial.isHomogeneous_X _ _)
    rw [coordinateEvaluationHom_X, ite_eq_left h0, ← vectorToProjectiveSpace_toProj v hv] at h2
    have h3 : IsLocalRing.closedPoint ℂ ∈ (⊥ : Scheme.Opens S) := h2 ▸ h
    exact h3.elim
  · intro h0
    exact vectorToComplexPoint_mem_projectiveSpaceBasicOpen v hv (MvPolynomial.X 0) one_pos
      (MvPolynomial.isHomogeneous_X _ _) (by rwa [coordinateEvaluationHom_X])

/-- The scaling action on the projective line multiplies the second homogeneous coordinate. -/
theorem masterTwoWeight_line_scaling (t : ℂˣ) (v : CoordinateSpace 1) (hv : v ≠ 0)
    (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0) :
    Point.map (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1))
      (lift (ClosedPointAction.pointsEquiv.symm t) (vectorToComplexPoint v hv)) =
        vectorToComplexPoint (n := 1) (![v 0, t * v 1] : Fin 2 → ℂ) hv' := by
  let _ : ModObj (Grp.X T) PL := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let _ : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint PL) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint PL) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have hsmul : ∀ (s : ℂˣ) (r : ComplexPoint PL), s • r =
      lift (ClosedPointAction.pointsEquiv.symm s) r ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
    intro s r
    change (ClosedPointAction.pointsEquiv.symm s) • r = _
    rw [Hom.smul_def]
    rfl
  let pInf : ComplexPoint PL := scalingActionEndpoint (B := S) (1 : Fin 2)
  have hfix : ∀ s : ℂˣ, s • pInf = pInf := by
    intro s
    refine (hsmul s pInf).trans ?_
    have h1 : lift (ClosedPointAction.pointsEquiv.symm s)
        (scalingActionEndpoint (B := S) (1 : Fin 2)) =
        lift (ClosedPointAction.pointsEquiv.symm s) (𝟙 (𝟙_ (Over S))) ≫
          (Grp.X T ◁ scalingActionEndpoint (B := S) (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change lift _ (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫ _ = _
    rw [h1, Category.assoc, scalingActionEndpoint_fixed, ← Category.assoc, lift_snd,
      Category.id_comp]
  exact (hsmul t _).symm.trans (projectiveLineChartAction_vector hfix t v hv hv')

/-- A function pulled back from the base takes the same value at all complex points. -/
theorem masterTwoWeight_evaluate_const {Z : Over S} (U : Z.left.Opens) (s : Γ(S, ⊤))
    (p q : ComplexPoint Z) (hp : p.underlying ∈ U) (hq : q.underlying ∈ U) :
    Point.evaluate U ((Z.hom.appLE ⊤ U le_top).hom s) p =
      Point.evaluate U ((Z.hom.appLE ⊤ U le_top).hom s) q := by
  let f : Z ⟶ Over.mk (𝟙 S) := Over.homMk Z.hom (Category.comp_id _)
  have h1 := complexPoint_evaluate_appLE f (U := (⊤ : Scheme.Opens S)) (V := U) le_top s p hp
  have h2 := complexPoint_evaluate_appLE f (U := (⊤ : Scheme.Opens S)) (V := U) le_top s q hq
  have h3 : Point.continuousMap f p = Point.continuousMap f q :=
    Over.OverMorphism.ext ((Over.w p).trans (Over.w q).symm)
  exact h1.trans ((congrArg _ h3).trans h2.symm)

/-- The quotient of the homogeneous coordinates is a function on the standard zero chart of the
projective line. -/
theorem masterTwoWeight_line_exists_quotient :
    ∃ θ : Γ((PL).left, D0), ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
      Point.evaluate D0 θ (vectorToComplexPoint v hv) * v 0 = v 1 := by
  have : LocallyOfFiniteType (PL).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  obtain ⟨U, -, hU, -, hfrac⟩ := masterTwoWeight_exists_charts (𝟙 PL)
  have h0 : (U 0).1 = D0 := masterTwoWeight_opens_ext (X := PL) fun p => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_vectorToComplexPoint p
    exact (hU _ v hv (Category.comp_id _) 0).trans (masterTwoWeight_line_mem_iff v hv).symm
  have key : ∀ O : (PL).left.Opens, (U 0).1 = O → ∃ θ : Γ((PL).left, O),
      ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
        Point.evaluate O θ (vectorToComplexPoint v hv) * v 0 = v 1 := by
    rintro _ rfl
    obtain ⟨θ, hθ⟩ := hfrac 0 1 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1)
    refine ⟨θ, fun v hv hv0 => ?_⟩
    have h1 := hθ _ v hv (Category.comp_id _) hv0
    rwa [pow_one, MvPolynomial.eval_X] at h1
  exact key _ h0

/-- On the standard zero chart of the projective line the affine coordinate is a nonzero constant
times the quotient of the homogeneous coordinates. -/
theorem masterTwoWeight_line_coordinate :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
      Point.evaluate D0 plChartS0 (vectorToComplexPoint v hv) * v 0 = κ * v 1 := by
  have h11 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h10 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hzero : Point.evaluate D0 plChartS0 (vectorToComplexPoint (n := 1) ![1, 0] h10) = 0 := by
    have hm := (masterTwoWeight_line_mem_iff ![1, 0] h10).mpr one_ne_zero
    have hne : (![(![1, 0] : Fin 2 → ℂ) 0,
        (Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) * (![1, 0] : Fin 2 → ℂ) 1] : Fin 2 → ℂ) ≠ 0 :=
      fun h => one_ne_zero (congrFun h 0)
    have h2 : vectorToComplexPoint (n := 1) _ hne = vectorToComplexPoint (n := 1) ![1, 0] h10 :=
      masterTwoWeight_vectorToComplexPoint_eq_of_smul h10 hne 1 fun i => by
        fin_cases i <;> simp
    have h1 := evaluate_plChartS0_scaling (Units.mk0 2 two_ne_zero) _ hm
    rw [masterTwoWeight_line_scaling _ _ h10 hne, h2] at h1
    have h3 : ((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ) = 2 := rfl
    rw [h3] at h1
    linear_combination -h1
  have hval : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
      Point.evaluate D0 plChartS0 (vectorToComplexPoint v hv) * v 0 =
        Point.evaluate D0 plChartS0 (vectorToComplexPoint (n := 1) ![1, 1] h11) * v 1 := by
    intro v hv h0
    by_cases h1 : v 1 = 0
    · have h2 : vectorToComplexPoint v hv = vectorToComplexPoint (n := 1) ![1, 0] h10 :=
        masterTwoWeight_vectorToComplexPoint_eq_of_smul h10 hv (v 0) fun i => by
          fin_cases i <;> simp [h1]
      rw [h2, hzero, h1, zero_mul, mul_zero]
    · have hm := (masterTwoWeight_line_mem_iff ![1, 1] h11).mpr one_ne_zero
      let t : ℂˣ := Units.mk0 (v 1 / v 0) (div_ne_zero h1 h0)
      have hne : (![(![1, 1] : Fin 2 → ℂ) 0, (t : ℂ) * (![1, 1] : Fin 2 → ℂ) 1] : Fin 2 → ℂ) ≠ 0 :=
        fun h => one_ne_zero (congrFun h 0)
      have h2 : vectorToComplexPoint v hv = vectorToComplexPoint (n := 1) _ hne :=
        masterTwoWeight_vectorToComplexPoint_eq_of_smul hne hv (v 0) fun i => by
          fin_cases i
          · simp
          · simp [t, mul_div_cancel₀ _ h0]
      have h3 := evaluate_plChartS0_scaling t _ hm
      rw [masterTwoWeight_line_scaling t _ h11 hne, ← h2] at h3
      rw [h3]
      change v 1 / v 0 * _ * v 0 = _
      field_simp
  refine ⟨_, ?_, hval⟩
  intro hκ
  obtain ⟨θ, hθ⟩ := masterTwoWeight_line_exists_quotient
  obtain ⟨c, d, hd⟩ := plChart_exists_const_add_s0_mul θ
  rw [← prodChartAlgebraMapEq, plChartAlgebraMapPsi, plChartPsi_algebraMap_struct] at hd
  have hev : ∀ (v : CoordinateSpace 1) (hv : v ≠ 0), v 0 ≠ 0 →
      Point.evaluate D0 θ (vectorToComplexPoint v hv) =
        Point.evaluate D0 (((PL).hom.appLE ⊤ D0 le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) (vectorToComplexPoint v hv) := by
    intro v hv h0
    obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom _ ((masterTwoWeight_line_mem_iff v hv).mpr h0)
    have h1 := hval v hv h0
    rw [hκ, zero_mul] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right h0
    rw [he] at h2
    rw [he, he, hd, map_add, map_mul, h2, zero_mul, add_zero]
  have hconst := masterTwoWeight_evaluate_const (Z := PL) D0
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) _ _
    ((masterTwoWeight_line_mem_iff ![1, 1] h11).mpr one_ne_zero)
    ((masterTwoWeight_line_mem_iff ![1, 0] h10).mpr one_ne_zero)
  have h1 := hθ ![1, 1] h11 one_ne_zero
  have h0 := hθ ![1, 0] h10 one_ne_zero
  rw [hev _ _ one_ne_zero] at h1 h0
  rw [hconst] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1 h0
  exact one_ne_zero (h1.symm.trans h0)

end HodgeAtoms
