module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_cases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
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
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

/-- Each fixed component is a smooth projective variety with normal weights `-1` and `1`, and at
every generic one-parameter subgroup the integral over the component of the two restricted classes
divided by the Euler class of the moving part of the constant sections is the value of the component
form. -/
@[blueprint "HodgeAtoms.seidelComponentForm_value"]
theorem seidelComponentForm_value (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
    (letI : ModObj (T).X (W[X, I]).over := g.action;
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V) ∧
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2) x,
    let res := fun a : BorelCohomologyRing F[X, I] ℂ =>
      (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2)) hw a)
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
        algebraMap P A num ∧
      ∀ c₁ c₂ : ℤ,
      let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      ev exc ≠ 0 →
      ∀ q : Polynomial (QRR.CohomologyRing F),
        q.toLaurent = gradedBundleEquivariantEulerClass F (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
      ∃ u : QRR.CohomologyRing F,
        u * q.eval 1 =
          ((c₂ : ℂ) • (res a).eval (algebraMap ℂ _ (c₁ : ℂ))) *
            ((-c₂ : ℂ) • (res b).eval (algebraMap ℂ _ ((c₁ - k * c₂ : ℤ) : ℂ))) ∧
        ev den * QRR.cohomologyForm F u = ev num := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  generalize hFc : seidelMasterComponent g
      ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j) = Fc0
  fin_cases j
  · have hFc0 : Fc0 = ⟨X.over, g.infinityComponent⟩ := by
      rw [← hFc]
      exact seidelMasterComponent_eq g .X
    subst hFc0
    exact seidelComponentForm_value_X X I r hr hcodim g k hk
  · have hFc0 : Fc0 = ⟨Zc[X.over, I], g.centerComponent⟩ := by
      rw [← hFc]
      exact seidelMasterComponent_eq g .Z
    subst hFc0
    exact seidelComponentForm_value_Z X I r hr hcodim g k hk
  · have hFc0 : Fc0 = ⟨Blc[X.over, I], g.special⟩ := by
      rw [← hFc]
      exact seidelMasterComponent_eq g .Xt
    subst hFc0
    exact seidelComponentForm_value_Xt X I r hr hcodim g k hk

end HodgeAtoms
