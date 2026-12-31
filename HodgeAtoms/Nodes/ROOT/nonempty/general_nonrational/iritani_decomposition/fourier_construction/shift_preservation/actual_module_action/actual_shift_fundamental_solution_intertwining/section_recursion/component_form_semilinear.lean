module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_negate_z
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The fixed-component integrals are additive in both classes, linear in the first and semilinear in
the second. -/
@[blueprint "HodgeAtoms.seidelComponentForm_semilinear"]
theorem seidelComponentForm_semilinear (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (x x' y y' : L[X, I]) (c : A),
      seidelComponentForm X I r hr hcodim g k (x + x') y j =
        seidelComponentForm X I r hr hcodim g k x y j +
          seidelComponentForm X I r hr hcodim g k x' y j ∧
      seidelComponentForm X I r hr hcodim g k x (y + y') j =
        seidelComponentForm X I r hr hcodim g k x y j +
          seidelComponentForm X I r hr hcodim g k x y' j ∧
      seidelComponentForm X I r hr hcodim g k (c • x) y j =
        c * seidelComponentForm X I r hr hcodim g k x y j ∧
      seidelComponentForm X I r hr hcodim g k x (c • y) j =
        homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ c) *
          seidelComponentForm X I r hr hcodim g k x y j := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  intro x x' y y' c
  have key : ∀ {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (z : Y), t • z = z)
      (J : LocalizedBorelLoopCohomology Y ℂ →ₗ[A] A)
      (f a a' b b' : LocalizedBorelLoopCohomology Y ℂ),
      J ((a + a') * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) =
        J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) +
          J (a' * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) ∧
      J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (b + b'))) =
        J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) +
          J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b')) ∧
      J ((c • a) * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) =
        c * J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) ∧
      J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y (c • b))) =
        homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ c) *
          J (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) := by
    intro Y _ _ _ htriv J f a a' b b'
    have hcomm : ∀ (u z : LocalizedBorelLoopCohomology Y ℂ) (d : A),
        u * (d • z) = d • (u * z) := by
      intro u z d
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => rw [smul_add, mul_add, mul_add, smul_add, hz₁, hz₂]
      | tmul s p =>
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ => rw [add_mul, add_mul, smul_add, hu₁, hu₂]
        | tmul s₁ p₁ =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
            show s₁ * (d * s) = d * (s₁ * s) from by ring]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_mul, add_mul, map_add]
    · rw [map_add, map_add, mul_add, map_add]
    · rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
    · rw [localizedBorelLoopFlip_smul, localizedBorelTranslate_smul Y htriv k,
        show a * f * (homogeneousParameterTranslationAlgEquiv ℂ k
            (homogeneousParameterNegateZ ℂ c) •
            localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) =
          homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ c) •
            (a * f * localizedBorelTranslate Y htriv k (localizedBorelLoopFlip Y b)) from by
          first
            | exact Algebra.mul_smul_comm _ _ _
            | exact mul_smul_comm _ _ _
            | exact hcomm _ _ _,
        map_smul, smul_eq_mul]
  have h1add : ∀ u v : L[X, I],
      (masterBorelRestrictionHom X.over I g (u + v)).1 =
        (masterBorelRestrictionHom X.over I g u).1 +
          (masterBorelRestrictionHom X.over I g v).1 := by
    intro u v
    exact (congrArg Prod.fst (map_add (masterBorelRestrictionHom X.over I g) u v)).trans
      (Prod.fst_add _ _)
  have h2add : ∀ u v : L[X, I],
      (masterBorelRestrictionHom X.over I g (u + v)).2.1 =
        (masterBorelRestrictionHom X.over I g u).2.1 +
          (masterBorelRestrictionHom X.over I g v).2.1 := by
    intro u v
    exact (congrArg (fun p => p.2.1) (map_add (masterBorelRestrictionHom X.over I g) u v)).trans (by
      rw [Prod.snd_add, Prod.fst_add])
  have h3add : ∀ u v : L[X, I],
      (masterBorelRestrictionHom X.over I g (u + v)).2.2 =
        (masterBorelRestrictionHom X.over I g u).2.2 +
          (masterBorelRestrictionHom X.over I g v).2.2 := by
    intro u v
    exact (congrArg (fun p => p.2.2) (map_add (masterBorelRestrictionHom X.over I g) u v)).trans (by
      rw [Prod.snd_add, Prod.snd_add])
  have h1smul : ∀ u : L[X, I],
      (masterBorelRestrictionHom X.over I g (c • u)).1 =
        c • (masterBorelRestrictionHom X.over I g u).1 := by
    intro u
    exact (congrArg Prod.fst
      (AlgHom.map_smul_of_tower (masterBorelRestrictionHom X.over I g) c u)).trans
      (Prod.smul_fst _ _)
  have h2smul : ∀ u : L[X, I],
      (masterBorelRestrictionHom X.over I g (c • u)).2.1 =
        c • (masterBorelRestrictionHom X.over I g u).2.1 := by
    intro u
    exact (congrArg (fun p => p.2.1)
      (AlgHom.map_smul_of_tower (masterBorelRestrictionHom X.over I g) c u)).trans (by
      rw [Prod.smul_snd, Prod.smul_fst])
  have h3smul : ∀ u : L[X, I],
      (masterBorelRestrictionHom X.over I g (c • u)).2.2 =
        c • (masterBorelRestrictionHom X.over I g u).2.2 := by
    intro u
    exact (congrArg (fun p => p.2.2)
      (AlgHom.map_smul_of_tower (masterBorelRestrictionHom X.over I g) c u)).trans (by
      rw [Prod.smul_snd, Prod.smul_snd])
  rw [seidelComponentForm_eq]
  fin_cases j
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1add x x']
      exact (key (fun _ _ => rfl) (masterComponentIntegralX X) _ _ _ _ 0).1
    · rw [h1add y y']
      exact (key (fun _ _ => rfl) (masterComponentIntegralX X) _ _ 0 _ _).2.1
    · rw [h1smul x]
      exact (key (fun _ _ => rfl) (masterComponentIntegralX X) _ _ 0 _ 0).2.2.1
    · rw [h1smul y]
      exact (key (fun _ _ => rfl) (masterComponentIntegralX X) _ _ 0 _ 0).2.2.2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h2add x x']
      exact (key (fun _ _ => rfl) (masterComponentIntegralZ X I) _ _ _ _ 0).1
    · rw [h2add y y']
      exact (key (fun _ _ => rfl) (masterComponentIntegralZ X I) _ _ 0 _ _).2.1
    · rw [h2smul x]
      exact (key (fun _ _ => rfl) (masterComponentIntegralZ X I) _ _ 0 _ 0).2.2.1
    · rw [h2smul y]
      exact (key (fun _ _ => rfl) (masterComponentIntegralZ X I) _ _ 0 _ 0).2.2.2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h3add x x']
      exact (key (fun _ _ => rfl) (masterComponentIntegralXt X I) _ _ _ _ 0).1
    · rw [h3add y y']
      exact (key (fun _ _ => rfl) (masterComponentIntegralXt X I) _ _ 0 _ _).2.1
    · rw [h3smul x]
      exact (key (fun _ _ => rfl) (masterComponentIntegralXt X I) _ _ 0 _ 0).2.2.1
    · rw [h3smul y]
      exact (key (fun _ _ => rfl) (masterComponentIntegralXt X I) _ _ 0 _ 0).2.2.2

end HodgeAtoms
