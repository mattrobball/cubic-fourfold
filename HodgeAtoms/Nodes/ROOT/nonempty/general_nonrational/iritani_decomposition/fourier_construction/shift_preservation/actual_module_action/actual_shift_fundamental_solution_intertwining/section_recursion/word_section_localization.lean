module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_nil
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_nil
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_dual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.parameter_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_ordinary_degree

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


/-- The section invariants with two constant ends and a word of constant classes are the sums over
the fixed components of the products of the two ordered fundamental solutions. -/
@[blueprint "HodgeAtoms.seidelWordSection_eq_fixedSum"]
theorem seidelWordSection_eq_fixedSum (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a b : H) (na nb : ℕ), (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      ∀ (d : MasterCurveCoordinate N₁[X.over]), d.cocharacter = k → ∀ (w : List J),
      algebraMap P A (seidelWordSection X I r hr hcodim g k d a (w.map cls) b) =
        seidelWordFixedSum X I r hr hcodim g k B cor cls deg d a w b nb := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  obtain ⟨m, c, hpos, hfin, hbd⟩ := seidelWordSection_energy X I r hr hcodim g k hk
  let κ : D[X, I] → MasterCurveCoordinate N₁[X.over] := fun e => κ[e]
  have mκ : ∀ e, 0 ≤ m (κ e) := by
    intro e
    by_cases he : e = 0
    · have κ0 : κ 0 = 0 := by
        simp only [κ]
        rw [masterOrdinaryCoordinate_of_zero]
        exact map_zero _
      rw [he, κ0, map_zero]
    · exact (hpos e he).le
  have csub : ∀ (d : MasterCurveCoordinate N₁[X.over]) e,
      (d - κ e).cocharacter = d.cocharacter := by
    intro d e
    have h1 := map_add (MasterCurveCoordinate.finAddEquiv N₁[X.over]) (d - κ e) (κ e)
    have h2 : (κ e).cocharacter = 0 := seidelEffectiveCoordinate_cocharacter X I r hr hcodim g e
    rw [sub_add_cancel] at h1
    rw [MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply,
      MasterCurveCoordinate.finAddEquiv_apply] at h1
    have h3 : d.cocharacter = (d - κ e).cocharacter + (κ e).cocharacter :=
      congrFun (congrArg Prod.snd h1) 2
    rw [h3, h2, add_zero]
  -- the products of the letters with an end are homogeneous
  have dual : ∀ (x : H) (nx : ℕ), (∀ q, q ≠ nx → x q = 0) → ∀ (e : D[X, I]) (α : J) (u : List J),
      ∃ n : ℕ, n % 2 = (nx + deg α + (u.map deg).sum) % 2 ∧
        ∀ q, q ≠ n → B.symm (cor e 0 (x :: cls α :: u.map cls)) q = 0 := by
    intro x nx hx e α u
    have h := (geometricBorel_word_dual_class W[X, I] action B cor hin).2
      (J := Option J) (fun j => j.elim x cls) (fun j => j.elim nx deg)
      (fun j => by cases j with
        | none => exact hx
        | some j => exact hcls j) e (none :: some α :: u.map some) (by simp)
    simpa only [List.map_cons, List.map_map, Function.comp_def, Option.elim_none, Option.elim_some,
      List.sum_cons, ← Nat.add_assoc] using h
  have main : ∀ (n : ℕ) (w : List J), w.length = n → ∀ (a b : H) (na nb : ℕ),
      (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      ∀ d : MasterCurveCoordinate N₁[X.over], d.cocharacter = k →
      algebraMap P A (seidelWordSection X I r hr hcodim g k d a (w.map cls) b) =
        seidelWordFixedSum X I r hr hcodim g k B cor cls deg d a w b nb := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro w hw a b na nb ha hb d hd
    cases w with
    | nil =>
      rw [seidelWordFixedSum_nil]
      exact seidelWordSection_nil X I r hr hcodim g k hk B cor hin d hd a b
    | cons α w =>
      let σ : Fin 3 → MasterCurveCoordinate N₁[X.over] :=
        fun j => masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k
      let s : Finset D[X, I] := (hfin (m d - c)).toFinset ∪
        Finset.univ.biUnion (fun j => (hfin (m (d - σ j))).toFinset)
      have hs1 : ∀ e, e ∉ s → ∀ a w b,
          seidelWordSection X I r hr hcodim g k (d - κ e) a w b = 0 := by
        intro e he a w b
        by_contra hne
        refine he (Finset.mem_union_left _ ?_)
        rw [Set.Finite.mem_toFinset]
        have := hbd (d - κ e) a w b ((csub d e).trans hd) hne
        rw [map_sub] at this
        change m (κ e) ≤ _
        omega
      have hs2 : ∀ e p q : D[X, I], ∀ j, κ e + κ p + κ q = d - σ j → e ∈ s := by
        intro e p q j hj
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        rw [Set.Finite.mem_toFinset]
        change m (κ e) ≤ _
        rw [← hj, map_add, map_add]
        have := mκ p
        have := mκ q
        omega
      have r1 := congrArg (algebraMap P A) (seidelWordSection_recursion X I r hr hcodim g k hk B cor
        hin cls deg hcls a b na nb ha hb d hd α w s hs1)
      have r2 := seidelWordFixedSum_recursion X I r hr hcodim g k hk B cor hin cls deg hcls
        a b na nb ha hb d α w s hs2
      have hz : IsUnit (algebraMap P A (MvPolynomial.X false)) := by
        have := homogeneousParameter_linear_isUnit 1 0 (Or.inl one_ne_zero)
        rwa [MvPolynomial.C_0, zero_mul, add_zero, MvPolynomial.C_1, one_mul] at this
      refine hz.mul_left_cancel (Eq.trans ?_ r2.symm)
      rw [← map_mul]
      refine r1.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      have len : ∀ V : Finset (Fin w.length),
          ((V.sort (· ≤ ·)).map w.get).length < n := by
        intro V
        rw [List.length_map, Finset.length_sort]
        have h1 := Finset.card_le_univ V
        rw [Fintype.card_fin] at h1
        rw [List.length_cons] at hw
        omega
      obtain ⟨n1, _, h1⟩ := dual a na ha e α ((U.sort (· ≤ ·)).map w.get)
      obtain ⟨n2, p2, h2⟩ := dual b nb hb e α ((Uᶜ.sort (· ≤ ·)).map w.get)
      have i1 := ih _ (len Uᶜ) _ rfl _ b n1 nb h1 hb (d - κ e) ((csub d e).trans hd)
      have i2 := ih _ (len U) _ rfl a _ na n2 ha h2 (d - κ e) ((csub d e).trans hd)
      rw [seidelWordFixedSum_parity X I r hr hcodim g k B cor cls deg _ _ _ _ _ _ p2] at i2
      dsimp only
      rw [map_mul, map_sub, map_mul, map_intCast, map_pow, map_neg, map_one]
      exact congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) i1 (congrArg₂ (· * ·) rfl i2))
  intro a b na nb ha hb d hd w
  exact main _ w rfl a b na nb ha hb d hd

end HodgeAtoms
