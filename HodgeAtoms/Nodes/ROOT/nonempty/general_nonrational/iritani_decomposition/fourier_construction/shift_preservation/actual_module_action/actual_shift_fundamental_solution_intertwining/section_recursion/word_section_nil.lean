module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_dual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.one_letter_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.one_letter_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.two_ended_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.parameter_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_separates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_ordinary_degree
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Tactic.LinearCombination
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum.api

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
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- Without letters the section invariants are the sums over the fixed components. -/
@[blueprint "HodgeAtoms.seidelWordSection_nil"]
theorem seidelWordSection_nil (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (d : MasterCurveCoordinate N₁[X.over]), d.cocharacter = k → ∀ a b : H,
      algebraMap P A (seidelWordSection X I r hr hcodim g k d a [] b) =
        seidelEndFixedSum X I r hr hcodim g k B cor d a b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  let sec := seidelWordSection X I r hr hcodim g k
  let R := seidelEndFixedSum X I r hr hcodim g k B cor
  let κ : D[X, I] → MasterCurveCoordinate N₁[X.over] := fun e => κ[e]
  let σ : Fin 3 → ℤ → MasterCurveCoordinate N₁[X.over] :=
    fun j t => masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) t
  let χ := masterCurveDegreeTwoCharacter X I r hr hcodim g
  let h : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2 → H := fun ξ => DirectSum.of (fun i : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ
  let φ : Polynomial ℂ →+* A := (algebraMap P A).comp
    (Polynomial.aeval (R := ℂ) (MvPolynomial.X true : P)).toRingHom
  let φ' : Polynomial ℂ →+* A := (algebraMap P A).comp (Polynomial.aeval (R := ℂ)
    (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P)).toRingHom
  obtain ⟨m, c, hpos, hfin, hbd⟩ := seidelWordSection_energy X I r hr hcodim g k hk
  have secl := fun d a a' b b' => seidelWordSection_semilinear X I r hr hcodim g k d a a' b b' []
  have Rl := seidelEndFixedSum_semilinear X I r hr hcodim g k B cor hin
  let E : MasterCurveCoordinate N₁[X.over] → H →+ H →+ A := fun d =>
    if d.cocharacter = k then
      AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => algebraMap P A (sec d a [] b) - R d a b) (by
          intro b b'
          have e₁ : algebraMap P A (sec d a [] (b + b')) =
              algebraMap P A (sec d a [] b) + algebraMap P A (sec d a [] b') :=
            (congrArg (algebraMap P A) (secl d a 0 b b' 0).2.1).trans (map_add _ _ _)
          have e₂ : R d a (b + b') = R d a b + R d a b' := (Rl d a 0 b b' 0).2.1
          rw [e₁, e₂]
          ring)) (by
        intro a a'
        refine AddMonoidHom.ext fun b => ?_
        change algebraMap P A (sec d (a + a') [] b) - R d (a + a') b =
          (algebraMap P A (sec d a [] b) - R d a b) + (algebraMap P A (sec d a' [] b) - R d a' b)
        have e₁ : algebraMap P A (sec d (a + a') [] b) =
            algebraMap P A (sec d a [] b) + algebraMap P A (sec d a' [] b) :=
          (congrArg (algebraMap P A) (secl d a a' b 0 0).1).trans (map_add _ _ _)
        have e₂ : R d (a + a') b = R d a b + R d a' b := (Rl d a a' b 0 0).1
        rw [e₁, e₂]
        ring)
    else 0
  have hE : ∀ d, d.cocharacter = k → ∀ a b, E d a b = algebraMap P A (sec d a [] b) - R d a b := by
    intro d hd a b
    simp only [E, if_pos hd]
    rfl
  have hE0 : ∀ d, ¬ d.cocharacter = k → E d = 0 := fun d hd => if_neg hd
  have κ0 : κ 0 = 0 := by
    simp only [κ]
    rw [masterOrdinaryCoordinate_of_zero]
    exact map_zero _
  have mκ : ∀ e, 0 ≤ m (κ e) := by
    intro e
    by_cases he : e = 0
    · rw [he, κ0, map_zero]
    · exact (hpos e he).le
  have cκ : ∀ e, (κ e).cocharacter = 0 := seidelEffectiveCoordinate_cocharacter X I r hr hcodim g
  have cadd : ∀ x y : MasterCurveCoordinate N₁[X.over],
      (x + y).cocharacter = x.cocharacter + y.cocharacter := by
    intro x y
    have h := map_add (MasterCurveCoordinate.finAddEquiv N₁[X.over]) x y
    rw [MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply,
      MasterCurveCoordinate.finAddEquiv_apply] at h
    exact congrFun (congrArg Prod.snd h) 2
  have csub : ∀ (d : MasterCurveCoordinate N₁[X.over]) e, (d - κ e).cocharacter = d.cocharacter := by
    intro d e
    have := cadd (d - κ e) (κ e)
    rw [sub_add_cancel, cκ, add_zero] at this
    exact this.symm
  have cσ : ∀ j, (σ j k).cocharacter = k := by
    intro j
    fin_cases j
    · exact congrArg MasterCurveCoordinate.cocharacter (masterSectionClass_X (N1 := N₁[X.over]) k)
    · exact congrArg MasterCurveCoordinate.cocharacter (masterSectionClass_Z (N1 := N₁[X.over]) k)
    · exact congrArg MasterCurveCoordinate.cocharacter (masterSectionClass_Xt (N1 := N₁[X.over]) k)
  have σk : ∀ j ξ, χ ξ (σ j k) = k * χ ξ (σ j 1) := by
    intro j ξ
    rcases hk with rfl | rfl
    · have : σ j (-1) = -σ j 1 := by
        apply (MasterCurveCoordinate.finAddEquiv N₁[X.over]).injective
        rw [map_neg]
        fin_cases j <;> simp only [σ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, masterSectionClass_X,
          masterSectionClass_Z, masterSectionClass_Xt, MasterCurveCoordinate.finAddEquiv_apply,
          Prod.neg_mk, neg_zero, Matrix.neg_cons, Matrix.neg_empty, neg_neg]
      rw [this, map_neg, Int.cast_neg, Int.cast_one, neg_one_mul]
    · rw [Int.cast_one, one_mul]
  have σinj : ∀ i j, i ≠ j → σ i 1 - σ j 1 ≠ 0 := by
    intro i j hij h0
    have h1 := congrArg (MasterCurveCoordinate.finAddEquiv N₁[X.over]) (sub_eq_zero.mp h0)
    have h2 := congrFun (congrArg Prod.snd h1) 0
    have h3 := congrFun (congrArg Prod.snd h1) 1
    fin_cases i <;> fin_cases j <;> simp [σ, masterSectionClass_X, masterSectionClass_Z,
      masterSectionClass_Xt, MasterCurveCoordinate.finAddEquiv_apply] at hij h2 h3
  -- the class of degree two is central
  have hcomm : ∀ ξ (x : H), h ξ * x = x * h ξ := fun ξ x =>
    borelCohomologyRing_commute_of_supported_two F[X, I] (h ξ)
      (fun _ hr => DirectSum.of_eq_of_ne _ _ _ hr) x
  have hcommR : ∀ ξ (p : Polynomial ℂ) (x : H), h ξ * (p • x) = p • (h ξ * x) := by
    intro ξ p x
    change h ξ * (Polynomial.aeval (borelLambda F[X, I] ℂ) p * x) =
      Polynomial.aeval (borelLambda F[X, I] ℂ) p * (h ξ * x)
    rw [← mul_assoc, hcomm, mul_assoc]
  obtain ⟨n, hnil⟩ := masterComponentSupport_nilpotent X I r hr hcodim g
  obtain ⟨N, hdec⟩ := masterComponentSupport_decomposition X I r hr hcodim g
  have dual := (geometricBorel_word_dual_class W[X, I] action B cor hin).1
  -- the relation for homogeneous ends
  have relh : ∀ d, d.cocharacter = k → (∀ e, e ≠ 0 → E (d - κ e) = 0) → ∀ ξ (na nb : ℕ) (a b : H),
      (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      algebraMap P A (MvPolynomial.C (χ ξ d) * MvPolynomial.X false) * E d a b =
        E d (h ξ * a) b - E d a (h ξ * b) := by
    intro d hd low ξ na nb a b ha hb
    let s : Finset D[X, I] := (hfin (m d - c)).toFinset ∪
      Finset.univ.biUnion (fun j => (hfin (m (d - σ j k))).toFinset) ∪ {0}
    have hs1 : ∀ e, e ∉ s → ∀ a w b, sec (d - κ e) a w b = 0 := by
      intro e he a w b
      by_contra hne
      refine he (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      rw [Set.Finite.mem_toFinset]
      have := hbd (d - κ e) a w b ((csub d e).trans hd) hne
      rw [map_sub] at this
      change m (κ e) ≤ _
      omega
    have hs2 : ∀ e p q : D[X, I], ∀ j, κ e + κ p + κ q = d - σ j k → e ∈ s := by
      intro e p q j hj
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [Set.Finite.mem_toFinset]
      change m (κ e) ≤ _
      rw [← hj, map_add, map_add]
      have := mκ p
      have := mκ q
      omega
    have h0s : (0 : D[X, I]) ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have r1 := congrArg (algebraMap P A)
      (seidelWordSection_one_letter X I r hr hcodim g k hk B cor hin ξ a b na nb ha hb d hd s hs1)
    have r2 := seidelEndFixedSum_one_letter X I r hr hcodim g k hk B cor hin ξ a b na nb ha hb d s hs2
    have r3 := congrArg₂ (· - ·) r1 r2
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 h0s] at r3
    · have hd0 : d - κ[(0 : D[X, I])] = d := by
        change d - κ 0 = d
        rw [κ0, sub_zero]
      rw [hd0, dual, dual] at r3
      rw [hE d hd, hE d hd, hE d hd, hcomm ξ a, hcomm ξ b]
      simp only [map_mul, map_sub] at r3 ⊢
      linear_combination r3
    · intro e _ he
      have hz : ∀ x y : H, algebraMap P A (sec (d - κ[e]) x [] y) - R (d - κ[e]) x y = 0 := by
        intro x y
        have := hE (d - κ e) ((csub d e).trans hd) x y
        rw [low e he] at this
        exact this.symm
      rw [map_sub]
      linear_combination hz (B.symm (cor e 0 [a, h ξ])) b - hz a (B.symm (cor e 0 [b, h ξ]))
  have hom : ∀ (x : H) (Q : H → Prop), Q 0 → (∀ u v, Q u → Q v → Q (u + v)) →
      (∀ (i : ℕ) (u : H), (∀ q, q ≠ i → u q = 0) → Q u) → Q x := by
    intro x Q q0 qa qh
    induction x using DirectSum.induction_on with
    | zero => exact q0
    | of i y => exact qh i _ fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
    | add u v hu hv => exact qa u v hu hv
  have rel : ∀ d, (∀ e, e ≠ 0 → E (d - κ e) = 0) → ∀ ξ a b,
      algebraMap P A (MvPolynomial.C (χ ξ d) * MvPolynomial.X false) * E d a b =
        E d (h ξ * a) b - E d a (h ξ * b) := by
    intro d low ξ a b
    by_cases hd : d.cocharacter = k
    · refine hom a (fun a => _ * E d a b = E d (h ξ * a) b - E d a (h ξ * b)) ?_ ?_ ?_
      · simp only [mul_zero, map_zero, AddMonoidHom.zero_apply, sub_zero]
      · intro u v hu hv
        simp only [mul_add, map_add, AddMonoidHom.add_apply] at hu hv ⊢
        linear_combination hu + hv
      · intro na a ha
        refine hom b (fun b => _ * E d a b = E d (h ξ * a) b - E d a (h ξ * b)) ?_ ?_ ?_
        · simp only [mul_zero, map_zero, sub_zero]
        · intro u v hu hv
          simp only [mul_add, map_add] at hu hv ⊢
          linear_combination hu + hv
        · intro nb b hb
          exact relh d hd low ξ na nb a b ha hb
    · rw [hE0 d hd]
      simp only [AddMonoidHom.zero_apply, mul_zero, sub_zero]
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' ≤ c ∧ ∀ j, c' ≤ m (σ j k) :=
    ⟨min c (min (m (σ 0 k)) (min (m (σ 1 k)) (m (σ 2 k)))), by omega, by
      intro j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega⟩
  have Kmul : ∀ j (x a : H), a ∈ masterComponentSupport X I g j →
      x * a ∈ masterComponentSupport X I g j := by
    intro j x a ha
    rw [mem_masterComponentSupport] at ha ⊢
    have e : ((1 : A) ⊗ₜ[P] (Polynomial.C (x * a) : BorelLoopCohomologyRing F[X, I] ℂ)) =
        ((1 : A) ⊗ₜ[P] (Polynomial.C x : BorelLoopCohomologyRing F[X, I] ℂ)) *
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Polynomial.C_mul]
    let : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    let : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    let : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    let : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    let ρ := masterBorelRestrictionHom X.over I g
    let u := ρ ((1 : A) ⊗ₜ[P] (Polynomial.C x : BorelLoopCohomologyRing F[X, I] ℂ))
    have key := (congrArg ρ e).trans (map_mul ρ _ _)
    exact ⟨fun h0 => (congrArg (fun v => v.1) key).trans
        ((congrArg (u.1 * ·) (ha.1 h0)).trans (mul_zero _)),
      fun h0 => (congrArg (fun v => v.2.1) key).trans
        ((congrArg (u.2.1 * ·) (ha.2.1 h0)).trans (mul_zero _)),
      fun h0 => (congrArg (fun v => v.2.2) key).trans
        ((congrArg (u.2.2 * ·) (ha.2.2 h0)).trans (mul_zero _))⟩
  have main : ∀ d, E d = 0 := by
    refine two_ended_forms_eq_zero E κ m c' hpos ?_ φ φ' ?_ ?_
      (fun ξ => AddMonoidHom.mulLeft (h ξ)) hcommR
      (fun ξ d => algebraMap P A (MvPolynomial.C (χ ξ d) * MvPolynomial.X false)) rel
      (masterComponentSupport X I g) ?_ ?_ ?_
      (fun ξ j => Polynomial.C (χ ξ (σ j 1)) * Polynomial.X) n ?_ (fun j => σ j k) ?_ ?_
    · -- bounded below
      intro d a b hne
      by_contra hlt
      apply hne
      by_cases hd : d.cocharacter = k
      · have h1 : sec d a [] b = 0 := by
          by_contra h0
          have := hbd d a [] b hd h0
          have := hc'.1
          omega
        have h2 : R d a b = 0 := by
          simp only [R]
          rw [seidelEndFixedSum_eq]
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p hp => ?_
          rw [Set.Finite.mem_toFinset] at hp
          have hm : m (κ p.1 + κ p.2) = m (d - σ j k) := congrArg m hp
          rw [map_add, map_sub] at hm
          have := mκ p.1
          have := mκ p.2
          have := hc'.2 j
          omega
        rw [hE d hd, h1, h2, map_zero, sub_zero]
      · rw [hE0 d hd]
        rfl
    · intro d p a b
      by_cases hd : d.cocharacter = k
      · have e₁ : algebraMap P A (sec d (p • a) [] b) = φ p * algebraMap P A (sec d a [] b) :=
          (congrArg (algebraMap P A) (secl d a 0 b 0 p).2.2.1).trans (map_mul _ _ _)
        have e₂ : R d (p • a) b = φ p * R d a b := (Rl d a 0 b 0 p).2.2.1
        rw [hE d hd, hE d hd, e₁, e₂, mul_sub]
      · rw [hE0 d hd]
        simp only [AddMonoidHom.zero_apply, mul_zero]
    · intro d p a b
      by_cases hd : d.cocharacter = k
      · have e₁ : algebraMap P A (sec d a [] (p • b)) = φ' p * algebraMap P A (sec d a [] b) :=
          (congrArg (algebraMap P A) (secl d a 0 b 0 p).2.2.2).trans (map_mul _ _ _)
        have e₂ : R d a (p • b) = φ' p * R d a b := (Rl d a 0 b 0 p).2.2.2
        rw [hE d hd, hE d hd, e₁, e₂, mul_sub]
      · rw [hE0 d hd]
        simp only [AddMonoidHom.zero_apply, mul_zero]
    · -- supports are stable under the parameter
      exact fun j p a ha => Kmul j _ a ha
    · exact fun j ξ a ha => Kmul j _ a ha
    · -- splitting
      intro a
      have hu : IsUnit (φ (Polynomial.X ^ N)) := by
        rw [map_pow]
        refine IsUnit.pow N ?_
        have := homogeneousParameter_linear_isUnit 0 1 (Or.inr one_ne_zero)
        rw [MvPolynomial.C_0, zero_mul, zero_add, MvPolynomial.C_1, one_mul] at this
        change IsUnit (algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) Polynomial.X))
        rw [Polynomial.aeval_X]
        exact this
      have hu' : IsUnit (φ' (Polynomial.X ^ N)) := by
        rw [map_pow]
        refine IsUnit.pow N ?_
        have := homogeneousParameter_linear_isUnit (-(k : ℂ)) 1 (Or.inr one_ne_zero)
        change IsUnit (algebraMap P A (Polynomial.aeval
          (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) Polynomial.X))
        rw [Polynomial.aeval_X]
        convert this using 2
        rw [map_neg, MvPolynomial.C_1]
        ring
      have hx : ∃ x : Fin 3 → H, (∀ j, x j ∈ masterComponentSupport X I g j) ∧
          borelLambda F[X, I] ℂ ^ N * a = ∑ j, x j := by
        refine hom a (fun a => ∃ x : Fin 3 → H, (∀ j, x j ∈ masterComponentSupport X I g j) ∧
          borelLambda F[X, I] ℂ ^ N * a = ∑ j, x j) ?_ ?_ ?_
        · exact ⟨0, fun j => zero_mem _, by simp⟩
        · rintro u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
          exact ⟨x + y, fun j => add_mem (hx j) (hy j), by
            rw [mul_add, hu, hv, ← Finset.sum_add_distrib]; rfl⟩
        · intro i u hu
          obtain ⟨x, hx, hs⟩ := hdec i u hu
          exact ⟨x, fun j => (hx j).1, hs⟩
      obtain ⟨x, hx, hs⟩ := hx
      refine ⟨Polynomial.X ^ N, x, hu, hu', hx, ?_⟩
      rw [← hs]
      change Polynomial.aeval (borelLambda F[X, I] ℂ) (Polynomial.X ^ N) * a = _
      rw [map_pow, Polynomial.aeval_X]
    · -- nilpotency
      intro ξ j a ha
      let u : H := h ξ - χ ξ (σ j 1) • borelLambda F[X, I] ℂ
      have e : (fun x : H => (AddMonoidHom.mulLeft (h ξ)) x -
          (Polynomial.C (χ ξ (σ j 1)) * Polynomial.X : Polynomial ℂ) • x) = fun x => u * x := by
        funext x
        change h ξ * x - Polynomial.aeval (borelLambda F[X, I] ℂ)
          (Polynomial.C (χ ξ (σ j 1)) * Polynomial.X) * x = u * x
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, ← sub_mul]
      rw [e]
      exact (congrFun (mul_left_iterate u n) a).trans (hnil ξ j a ha)
    · -- separation
      intro i j d
      by_cases hij : i = j ∧ d = σ j k
      · exact Or.inl hij
      right
      have key : ∀ ξ, algebraMap P A (MvPolynomial.C (χ ξ d) * MvPolynomial.X false) -
          φ (Polynomial.C (χ ξ (σ i 1)) * Polynomial.X) +
          φ' (Polynomial.C (χ ξ (σ j 1)) * Polynomial.X) =
          algebraMap P A (MvPolynomial.C (χ ξ (d - σ j k)) * MvPolynomial.X false +
            MvPolynomial.C (-χ ξ (σ i 1 - σ j 1)) * MvPolynomial.X true) := by
        intro ξ
        change _ - algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) _) +
          algebraMap P A (Polynomial.aeval (MvPolynomial.X true - MvPolynomial.C (k : ℂ) *
            MvPolynomial.X false : P) _) = _
        rw [← map_sub, ← map_add]
        congr 1
        simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
          map_sub, map_neg, σk]
        ring
      by_cases h1 : i = j
      · have h2 : d - σ j k ≠ 0 := fun h0 => hij ⟨h1, sub_eq_zero.mp h0⟩
        obtain ⟨ξ, hξ⟩ := masterCurveDegreeTwoCharacter_separates X I r hr hcodim g _ h2
        refine ⟨ξ, ?_⟩
        rw [key]
        exact homogeneousParameter_linear_isUnit _ _ (Or.inl hξ)
      · obtain ⟨ξ, hξ⟩ := masterCurveDegreeTwoCharacter_separates X I r hr hcodim g _ (σinj i j h1)
        refine ⟨ξ, ?_⟩
        rw [key]
        exact homogeneousParameter_linear_isUnit _ _ (Or.inr (neg_ne_zero.mpr hξ))
    · -- the constant sections
      intro j a ha b hb
      rw [hE _ (cσ j)]
      refine sub_eq_zero.mpr ?_
      exact (seidelWordSection_constant X I r hr hcodim g k hk j a ha b hb).trans
        (seidelEndFixedSum_constant X I r hr hcodim g k hk j B cor hin a ha b hb).symm
  intro d hd a b
  have := hE d hd a b
  rw [main d] at this
  exact (sub_eq_zero.mp this.symm)

end HodgeAtoms
