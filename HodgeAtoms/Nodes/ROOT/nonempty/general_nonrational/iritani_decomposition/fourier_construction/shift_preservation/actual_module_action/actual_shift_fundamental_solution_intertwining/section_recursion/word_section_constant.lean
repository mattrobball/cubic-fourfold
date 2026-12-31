module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelSlope_detects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_nonzero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_sum_of_value
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass.restrict_integer.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict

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
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The section invariant in the class of the constant sections over one fixed component, with ends
supported on that component, is the integral over that component. -/
@[blueprint "HodgeAtoms.seidelWordSection_constant"]
theorem seidelWordSection_constant (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ a ∈ masterComponentSupport X I g j, ∀ b ∈ masterComponentSupport X I g j,
      algebraMap P A (seidelWordSection X I r hr hcodim g k
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) a [] b) =
      seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro a ha b hb
  let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
    (masterCurveCoordinates X.over I r hr hcodim g).symm
      (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
  let x₀ := seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a)
  let x₁ := seidelGysinInfinity k F[X, I]
    (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))
  obtain ⟨den, num, exc, he, hden, hy, hval⟩ :=
    seidelConstantSection_value X I r hr hcodim g k hk j a ha b hb
  obtain ⟨ε₀, hε₀, s₀, hs₀, f₀, hf₀⟩ := seidelConstantSection_exists X I r hr hcodim g k hk j
  have huniq : ∀ ε, E.IsSectionClass ε sec → ε = ε₀ := fun ε h =>
    E.section_subsingleton (masterTarget_action_coordinates g)
      (masterEquivariantNumericalPairing X.over I r hr hcodim g) sec h hε₀
  have hlin : (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval fun i : Bool => if i then (1 : ℂ) else 0) h
    simp at h'
  have hexc : exc * (MvPolynomial.X true * MvPolynomial.X false *
      (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false)) ≠ 0 :=
    mul_ne_zero he (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _)
      (MvPolynomial.X_ne_zero _)) hlin)
  rw [seidelWordSection_eq]
  refine seidelSlope_detects _ _ den num _ hexc hden hy ?_
  intro c₁ c₂ ev hgood
  have hgood' : ev exc ≠ 0 ∧ (c₁ : ℂ) ≠ 0 ∧ (c₂ : ℂ) ≠ 0 ∧ (c₁ : ℂ) - k * c₂ ≠ 0 := by
    simp only [ev, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, if_true,
      Bool.false_eq_true, if_false] at hgood
    exact ⟨left_ne_zero_of_mul hgood,
      left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hgood)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hgood)),
      right_ne_zero_of_mul (right_ne_zero_of_mul hgood)⟩
  obtain ⟨h0, h1, h2, h3⟩ := hgood'
  have h1' : c₁ ≠ 0 := by exact_mod_cast h1
  have h2' : c₂ ≠ 0 := by exact_mod_cast h2
  have h3' : c₁ - k * c₂ ≠ 0 := by exact_mod_cast h3
  obtain ⟨values, hv, heval⟩ := seidelSection_restrict E sec [x₀, x₁] {ε₀}
    (fun ε => by
      rw [Finset.mem_singleton]
      exact ⟨fun h => h ▸ hε₀, huniq ε⟩) c₁ c₂
  rw [Finset.sum_singleton] at heval
  letI : ModObj (T₁).X E.variety.over :=
    Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
  letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
  letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
  let ins : Fin 2 → BorelCohomologyRing (ComplexPoint E.variety.over) ℂ :=
    ![torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes x₀),
      torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes x₁)]
  have hins : (fun i : Fin 2 => torusBorelOneParameterRestriction c₁ c₂
      (ComplexPoint E.variety.over) (E.classes ([x₀, x₁].get i))) = ins := by
    funext i
    fin_cases i <;> rfl
  have hval₀ : IsGeometricBorelDescendantValue E.variety 2 ε₀ ins (fun _ => 0) (values ε₀) := by
    rw [← hins]
    exact hv ε₀ (Finset.mem_singleton_self _)
  have hsum := isStableMapFixedComponentSum_of_value E.variety
    (isLoopTorusAction_restrict E.variety E.isLoopTorusAction c₁ c₂) 2 ε₀
    (Or.inl (E.isSectionClass_ne_zero hε₀)) ins (values ε₀) hval₀
  obtain ⟨h, hu, hh⟩ := (isStableMapFixedComponentSum_iff_values _ _ _ _ _).mp hsum
  let j₀ : ↥(representedStableMapNumericalFiber E.variety ε₀) :=
    ⟨(ε₀, s₀), (mem_representedStableMapNumericalFiber _ _ _).mpr ⟨hs₀, rfl⟩⟩
  have hzero : ∀ i, i ≠ j₀ → h i = 0 := by
    rintro ⟨⟨ε, s⟩, hm⟩ hne
    obtain ⟨hs, hε⟩ := (mem_representedStableMapNumericalFiber _ _ _).mp hm
    change ε = ε₀ at hε
    subst hε
    refine isStableMapFixedComponentValue_eq_zero E.variety 2 s ins _ (hh ⟨(ε, s), hm⟩) ?_
    intro M conn e he' hsep hf
    let : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
    let : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
    by_cases hA : ∃ u : M, ∀ x : ComplexPoint Fc[g, j].1,
        e 0 u ≠ E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))
    · obtain ⟨u, hu⟩ := hA
      refine List.prod_eq_zero (M₀ := BorelCohomologyRing M ℂ) (List.mem_ofFn.mpr ⟨(0 : Fin 2), ?_⟩)
      exact seidelGysinZero_pullback_eq_zero X I g k j c₁ c₂ h1' h2' h3' a ha M (e 0) (he' 0) u (hsep 0) hu
    by_cases hB : ∃ u : M, ∀ x : ComplexPoint Fc[g, j].1,
        e 1 u ≠ E.points (seidelFibreInfinity k F[X, I] (x ≫ Fc[g, j].2))
    · obtain ⟨u, hu⟩ := hB
      refine List.prod_eq_zero (M₀ := BorelCohomologyRing M ℂ) (List.mem_ofFn.mpr ⟨(1 : Fin 2), ?_⟩)
      exact seidelGysinInfinity_pullback_eq_zero X I g k j c₁ c₂ h1' h2' h3' b hb M (e 1) (he' 1)
        u (hsep 1) hu
    push_neg at hA hB
    obtain ⟨u⟩ := conn
    obtain ⟨x, hx⟩ := hA u
    obtain ⟨y, hy'⟩ := hB u
    obtain ⟨f, hfe⟩ := hf u
    have hss := seidelConstantSection_unique X I r hr hcodim g k hk j ε hε₀ s hs s₀ hs₀ f f₀
      ⟨x, y, (hfe 0).trans (congrArg _ hx), (hfe 1).trans (congrArg _ hy')⟩ hf₀
    subst hss
    exact absurd rfl hne
  have hone : (values ε₀).eval 1 = LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 (h j₀) := by
    have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) hu
    rw [map_sum, Finset.sum_eq_single j₀ (fun i _ hi => by rw [hzero i hi, map_zero])
      (fun hi => absurd (Finset.mem_univ _) hi), LaurentPolynomial.eval₂_toLaurent] at h'
    simpa [Polynomial.eval₂_eq_eval_map] using h'
  have hfin := hval c₁ c₂ h0 ε₀ hε₀ s₀ hs₀ f₀ hf₀ (h j₀) (hh j₀)
  rw [← hone] at hfin
  exact (congrArg (fun z => ev den * z) heval).trans hfin

end HodgeAtoms
