module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_ordinary_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.effective_fibre_cone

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


/-- The difference of the classes of the constant sections over two fixed components splits into two
nonzero effective classes only for the base and the blowup, and then one of them is the exceptional
fibre class. -/
@[blueprint "HodgeAtoms.masterSectionClass_splitting"]
theorem masterSectionClass_splitting (k : ℤ) (hk : k = -1 ∨ k = 1) (i j : Fin 3) (hij : i ≠ j)
    (p : D[X, I] × D[X, I])
    (hp : κ[p.1] + κ[p.2] = masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k -
      masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] i) k) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    ((i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)) ∧
      (κ[p.1] = MasterCurveCoordinate.mk 0 0 1 0 ∨ κ[p.2] = MasterCurveCoordinate.mk 0 0 1 0) := by
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  let v := fun d : D[X, I] => (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
  have hsum : v p.1 + v p.2 = e (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) -
      e (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] i) k) := by
    have := congrArg e hp
    rw [map_add, map_sub] at this
    simpa only [e, AddEquiv.apply_symm_apply] using this
  have nz : ∀ d : D[X, I], d ≠ 0 → v d ≠ 0 := by
    intro d hd h
    apply hd
    apply masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    rw [masterOrdinaryCoordinate_of_zero]
    exact Subtype.ext h
  have e0 : e (masterSectionClass .X k) = (0, ![-k, 0, k]) := by
    rw [masterSectionClass_X]
    exact MasterCurveCoordinate.finAddEquiv_apply _
  have e1 : e (masterSectionClass .Z k) = (0, ![0, -k, k]) := by
    rw [masterSectionClass_Z]
    exact MasterCurveCoordinate.finAddEquiv_apply _
  have e2 : e (masterSectionClass .Xt k) = (0, ![0, 0, k]) := by
    rw [masterSectionClass_Xt]
    exact MasterCurveCoordinate.finAddEquiv_apply _
  have t0 : ∀ d : D[X, I], (v d).2 2 = 0 := by
    intro d
    have h : e (e.symm (v d)) = v d := e.apply_symm_apply _
    rw [← h, show e (e.symm (v d)) = _ from MasterCurveCoordinate.finAddEquiv_apply _]
    exact seidelEffectiveCoordinate_cocharacter X I r hr hcodim g d
  have first : (v p.1).1 + (v p.2).1 = 0 := by
    have := congrArg Prod.fst hsum
    rw [Prod.fst_add, Prod.fst_sub] at this
    rw [this]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, e0, e1, e2, sub_self]
  have c1 := masterEffectiveOrdinaryCoordinate_fibre_cone X I r hr hcodim g p.1 p.2 first
  have c2 := masterEffectiveOrdinaryCoordinate_fibre_cone X I r hr hcodim g p.2 p.1
    ((add_comm _ _).trans first)
  change (v p.1).1 = 0 ∧ 0 ≤ (v p.1).2 0 ∧ 0 ≤ (v p.1).2 0 + (v p.1).2 1 at c1
  change (v p.2).1 = 0 ∧ 0 ≤ (v p.2).2 0 ∧ 0 ≤ (v p.2).2 0 + (v p.2).2 1 at c2
  have ext' : ∀ d : D[X, I], ∀ s t : ℤ, (v d).1 = 0 → (v d).2 0 = s → (v d).2 1 = t →
      v d = (0, ![s, t, 0]) := by
    intro d s t h h' h''
    refine Prod.ext h (funext fun q => ?_)
    fin_cases q
    · exact h'
    · exact h''
    · exact t0 d
  have n1 : ¬ ((v p.1).2 0 = 0 ∧ (v p.1).2 1 = 0) := by
    rintro ⟨h, h'⟩
    refine nz _ h1 ((ext' _ _ _ c1.1 h h').trans ?_)
    refine Prod.ext rfl (funext fun q => ?_)
    fin_cases q <;> rfl
  have n2 : ¬ ((v p.2).2 0 = 0 ∧ (v p.2).2 1 = 0) := by
    rintro ⟨h, h'⟩
    refine nz _ h2 ((ext' _ _ _ c2.1 h h').trans ?_)
    refine Prod.ext rfl (funext fun q => ?_)
    fin_cases q <;> rfl
  have out : ∀ d : D[X, I], (v d).1 = 0 → (v d).2 0 = 0 → (v d).2 1 = 1 →
      e.symm (v d) = MasterCurveCoordinate.mk 0 0 1 0 := by
    intro d h h' h''
    rw [ext' d 0 1 h h' h'']
    exact MasterCurveCoordinate.finAddEquiv_symm_apply _
  have s0 := congrFun (congrArg Prod.snd hsum) 0
  have s1 := congrFun (congrArg Prod.snd hsum) 1
  have goal : ((i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)) ∧
      (((v p.1).2 0 = 0 ∧ (v p.1).2 1 = 1) ∨ ((v p.2).2 0 = 0 ∧ (v p.2).2 1 = 1)) := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, e0, e1, e2, Prod.snd_add, Prod.snd_sub,
        Pi.add_apply, Pi.sub_apply, ne_eq, not_true_eq_false] at s0 s1 hij ⊢ <;>
      first
        | exact (hij rfl).elim
        | (simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false,
            false_or, or_self, true_and]; omega)
        | omega
  exact ⟨goal.1, goal.2.imp (fun h => out _ c1.1 h.1 h.2) (fun h => out _ c2.1 h.1 h.2)⟩

end HodgeAtoms
