module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot_smul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.atom_bulk_word_expand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.poly_loop_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_combination
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A standard frame basis atom gives a master Borel tangent coefficient: the
fundamental-solution tangent coefficient at the input monomial supported at
`(a, 0)` expands the same loop at infinity as the corresponding genus-zero
fundamental solution. -/
theorem masterBorelTangentCoefficient_of_stdAtom
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hone : frame.basis one = 1) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T').X W.over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses W.structureMap
    let HT := BorelCohomologyRing (ComplexPoint W.over) ℂ
    let A := Polynomial ℂ
    letI : Module (Polynomial ℂ) HT := Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
        (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
    let stdOdd (i : Fin N) : Bool := decide (frame.degree i % 2 = 1)
    let stdBulk (j : Fin N ×ₗ ℕ) : HT := ((Polynomial.X : A) ^ (ofLex j).2) • (frame.basis (ofLex j).1 : HT)
    let stdBulkOdd (j : Fin N ×ₗ ℕ) : Bool := stdOdd (ofLex j).1
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (a : Fin N) (d : D) (mu : Fin N →₀ ℕ)
        (hno : ∀ b ∈ mu.support, stdOdd b = true → mu b ≤ 1)
        (f : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ),
        let muTilde : (Fin N ×ₗ ℕ) →₀ ℕ := Finsupp.mapDomain (fun b => toLex (b, 0)) mu
        let stdCoeff : ℤ → HT := fun i =>
          if i = 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (frame.basis a) (stdOdd a) d muTilde 0
          else if i < 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (frame.basis a) (stdOdd a) d muTilde (-i).toNat
          else 0
        BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ f stdCoeff →
        MasterBorelTangentCoefficient X I g d f := by
  intro W D HT A stdOdd stdBulk stdBulkOdd B cor hB a d mu hno f muTilde stdCoeff hf
  classical
  letI : ModObj (T').X W.over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  letI : Module (Polynomial ℂ) HT := Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let Wpt := ComplexPoint W.over
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  have hodd : ∀ j, stdBulkOdd j = true → muTilde j ≤ 1 := by
    intro j hj
    by_cases hrange : j ∈ Set.range (fun b : Fin N => toLex (b, (0 : ℕ)))
    · rcases hrange with ⟨b, rfl⟩
      change stdOdd b = true at hj
      have hval : muTilde (toLex (b, (0 : ℕ))) = mu b := by
        dsimp only [muTilde]
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        by_cases hb : b ∈ mu.support
        · rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hne
            have hne' : toLex (b, (0 : ℕ)) ≠ toLex (a, (0 : ℕ)) := by
              intro h
              have hab : a = b := (congrArg Prod.fst (ofLex.injective h)).symm
              exact hne hab
            exact Finsupp.single_eq_of_ne (a := toLex (a, (0 : ℕ)))
              (a' := toLex (b, (0 : ℕ))) (b := mu a) hne'
          · intro hb'; exact (hb' hb).elim
        · have h0 : mu b = 0 := Finsupp.notMem_support_iff.mp hb
          rw [h0]
          exact Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ b := fun h => hb (h ▸ ha)
            have hne' : toLex (b, (0 : ℕ)) ≠ toLex (a, (0 : ℕ)) := by
              intro h
              have hab : a = b := (congrArg Prod.fst (ofLex.injective h)).symm
              exact hne hab
            exact Finsupp.single_eq_of_ne (a := toLex (a, (0 : ℕ)))
              (a' := toLex (b, (0 : ℕ))) (b := mu a) hne')
      rw [hval]
      by_cases hb : b ∈ mu.support
      · exact hno b hb hj
      · rw [Finsupp.notMem_support_iff.mp hb]; omega
    · have h0 : muTilde j = 0 := by
        dsimp only [muTilde]
        exact Finsupp.mapDomain_of_notMem_range mu j hrange
      rw [h0]; omega
  have hzero_poly : ∀ (i : ℤ) (d' : D) (m' : (Fin N ×ₗ ℕ) →₀ ℕ),
      fundamentalSolutionPolynomialCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd
        (0 : (Fin N × ℕ) →₀ A) d' m' i = 0 := by
    intro i d' m'
    refine fundamentalSolutionPolynomialCoefficient_above B stdBulk stdBulkOdd cor frame.basis stdOdd
      (0 : (Fin N × ℕ) →₀ A) d' m' i ?_
    intro term hterm
    simp at hterm
  let p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A) :=
    fun d' m' => if d' = 0 ∧ m' = 0 then Finsupp.single (a, 0) (1 : A) else 0
  have hp00 : p 0 0 = Finsupp.single (a, 0) (1 : A) := by simp [p]
  have hpoly : ∀ i : ℤ,
      fundamentalSolutionPolynomialCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd
        (Finsupp.single (a, 0) (1 : A)) d muTilde i = stdCoeff i := by
    intro i
    by_cases hi : i ≤ 0
    · let j : ℕ := (-i).toNat
      have hj : (j : ℤ) = -i := by
        dsimp only [j]
        exact Int.toNat_of_nonneg (by omega)
      have hij : -(j : ℤ) = i := by omega
      have hsingle : (Finsupp.single a (1 : A)).mapDomain (fun o : Fin N => (o, (0 : ℕ))) =
          Finsupp.single (a, 0) (1 : A) := Finsupp.mapDomain_single
      rw [← hsingle]
      conv_lhs => rw [← hij]
      rw [fundamentalSolutionPolynomialCoefficient_mapDomain_zero B stdBulk stdBulkOdd cor frame.basis stdOdd
        (Finsupp.single a (1 : A)) d muTilde j]
      rw [Finsupp.sum_single_index (by simp), one_smul]
      dsimp only [stdCoeff]
      by_cases hi0 : i = 0
      · have hj0 : j = 0 := by
          dsimp only [j]
          rw [hi0]
          rfl
        rw [hj0, hi0]
        rw [if_pos rfl]
      · have hineg : i < 0 := by omega
        rw [if_neg hi0, if_pos hineg]
    · have hpos : 0 < i := by omega
      have habove : fundamentalSolutionPolynomialCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd
          (Finsupp.single (a, 0) (1 : A)) d muTilde i = 0 := by
        refine fundamentalSolutionPolynomialCoefficient_above B stdBulk stdBulkOdd cor frame.basis stdOdd
          (Finsupp.single (a, 0) (1 : A)) d muTilde i ?_
        intro term hterm
        rw [Finsupp.mem_support_single] at hterm
        have h2 : term.2 = 0 := by rw [hterm.1]
        rw [h2]
        exact_mod_cast hpos
      rw [habove]
      dsimp only [stdCoeff]
      rw [if_neg (by omega : i ≠ 0), if_neg (by omega : ¬ i < 0)]
  have hcoeff : fundamentalSolutionTangentCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd p d muTilde =
      stdCoeff := by
    funext i
    rw [fundamentalSolutionTangentCoefficient_eq_sum B stdBulk stdBulkOdd cor frame.basis stdOdd p d muTilde i hodd]
    rw [Finset.sum_eq_single ((0 : D), d)]
    · rw [Finset.sum_eq_single ((0 : (Fin N ×ₗ ℕ) →₀ ℕ), muTilde)]
      · dsimp only
        have hsign : bulkKoszulSign (fun j => if stdBulkOdd j then (1 : ℤ) else 0)
            (((0 : (Fin N ×ₗ ℕ) →₀ ℕ).toMultiset.sort ++ muTilde.toMultiset.sort).get) = 1 := by
          rw [show (0 : (Fin N ×ₗ ℕ) →₀ ℕ).toMultiset.sort (· ≤ ·) = [] from by simp, List.nil_append]
          refine bulkKoszulSign_of_monotone _ _ (List.pairwise_iff_get.mp ?_)
          exact Multiset.pairwise_sort muTilde.toMultiset (· ≤ ·)
        rw [hsign, one_zsmul]
        change fundamentalSolutionPolynomialCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd
          (p 0 0) d muTilde i = stdCoeff i
        rw [hp00]
        exact hpoly i
      · intro powers hpowers hne
        have hne1 : powers.1 ≠ 0 := by
          intro h1
          apply hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hpowers
          have h2 : powers.2 = muTilde := by rw [← hsum, h1, zero_add]
          exact Prod.ext h1 h2
        have hpzero : p 0 powers.1 = 0 := by simp [p, hne1]
        rw [hpzero]
        simp [hzero_poly]
      · intro hmem
        exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp) hmem
    · intro degrees hdegrees hne
      apply Finset.sum_eq_zero
      intro powers hpowers
      have hne1 : degrees.1 ≠ 0 := by
        intro h1
        apply hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hdegrees
        have h2 : degrees.2 = d := by rw [← hsum, h1, zero_add]
        exact Prod.ext h1 h2
      have hpzero : p degrees.1 powers.1 = 0 := by simp [p, hne1]
      rw [hpzero]
      simp [hzero_poly]
    · intro hmem
      exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp) hmem
  refine (masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient X I g d f).2 ?_
  refine (geometricBorelTangentCoefficient_iff W d f).2 ?_
  refine ⟨ω, N, frame.basis, frame.degree, B, cor, ⟨one, hone⟩, frame.homogeneous, hB, ?_⟩
  refine ⟨p, muTilde, ?_⟩
  change BorelLoopExpansionAtInfinity Wpt ℂ f
    (fundamentalSolutionTangentCoefficient B stdBulk stdBulkOdd cor frame.basis stdOdd p d muTilde)
  rw [hcoeff]
  exact hf

/-- Every master loop with expansion given by a bulk coefficient family is a
finite polynomial-in-`λ` combination of master Borel tangent coefficients,
assuming graded symmetry of the geometric Borel correlators and a homogeneous
frame basis containing the unit. -/
theorem masterLoop_eq_sum_aeval_tangentCoefficients
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hone : frame.basis one = 1) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T').X W.over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module (Polynomial ℂ) HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool) (v : HT) (vOdd : Bool),
      let coeff (d : D) (m : J →₀ ℕ) : ℤ → HT := fun i =>
        if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
        else 0
    (hsym : ∀ (d : D) (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
      PureDegree p x → PureDegree q y →
      cor d k (pre ++ x :: y :: post) =
        ((-1 : A) ^ (p * q)) • cor d k (pre ++ y :: x :: post)) →
    ∀ (d : D) (m : J →₀ ℕ) (w : LocalizedBorelLoopCohomology Wpt ℂ),
      BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) →
      ∃ (iota : Type) (s : Finset iota) (P : iota → Polynomial ℂ)
        (f : iota → LocalizedBorelLoopCohomology Wpt ℂ),
        (∀ alpha ∈ s, MasterBorelTangentCoefficient X I g d (f alpha)) ∧
        w = ∑ alpha ∈ s, Polynomial.aeval (localizedLambda Wpt) (P alpha) * f alpha := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd coeff hsym d m w hw
  classical
  letI : DecidableEq J := fun a b => Classical.propDecidable (a = b)
  letI : ModObj (T').X W.over := masterTargetModObj g
  letI : MulAction ℂˣ Wpt := (masterTargetMulAction g : MulAction ℂˣ (ComplexPoint W.over))
  letI : ContinuousSMul ℂˣ Wpt :=
    (masterTarget_continuousSMul g : ContinuousSMul ℂˣ (ComplexPoint W.over))
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) HT :=
    Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let basisHT : Module.Basis (Fin N) (Polynomial ℂ) HT := frame.basis
  let stdOdd : Fin N → Bool := fun i => decide (frame.degree i % 2 = 1)
  let stdBulk : Fin N ×ₗ ℕ → HT := fun j =>
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) • basisHT (ofLex j).1
  let stdBulkOdd : Fin N ×ₗ ℕ → Bool := fun j => stdOdd (ofLex j).1
  have inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)) :=
    lambdaInjective Wpt ⟨N, basisHT, one, hone⟩
  have hadd : ∀ (d : D) (k : ℕ) (pre post : List HT) (x y : HT),
      cor d k (pre ++ (x + y) :: post) =
        cor d k (pre ++ x :: post) + cor d k (pre ++ y :: post) := by
    intro d k pre post x y
    exact correlator_slot_add_at (Y := W) cor hB.2 inj d k pre post x y
  have hsmul : ∀ (d : D) (k : ℕ) (pre post : List HT) (r : Polynomial ℂ) (x : HT),
      cor d k (pre ++ (r • x) :: post) = r • cor d k (pre ++ x :: post) := by
    intro d k pre post r x
    exact correlator_slot_smul_at (Y := W) cor hB.2 inj d k pre post r x
  have repr_eq_finsupp : ∀ (x : HT),
      x = (basisHT.repr x).sum (fun a c => c • basisHT a) := by
    intro x
    rw [Finsupp.sum]
    rw [Finset.sum_subset (Finset.subset_univ _)
      (fun a _ ha => by rw [Finsupp.notMem_support_iff.mp ha, zero_smul])]
    exact (basisHT.sum_repr x).symm
  have h_comb : ∀ {M : Type} [AddCommGroup M] [Module (Polynomial ℂ) M]
      (s : Finset (List J))
      (F : List J → (List (Fin N) →₀ Polynomial ℂ))
      (c : List J → Polynomial ℂ) (x : List (Fin N) → M),
      (∑ w ∈ s, c w • F w).sum (fun y a => a • x y) =
        ∑ y ∈ s.biUnion (fun w => (F w).support),
          (∑ w ∈ s, c w * F w y) • x y := by
    intro M _ _ s F c x
    have hsum_add : ∀ (t : Finset (List J)),
        (∑ w ∈ t, F w).sum (fun y a => a • x y) =
          ∑ w ∈ t, (F w).sum (fun y a => a • x y) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert w t hw ih =>
          rw [Finset.sum_insert hw, Finset.sum_insert hw]
          rw [Finsupp.sum_add_index' (h := fun y a => a • x y)
            (fun y => by simp) (fun y a b => by rw [add_smul])]
          rw [ih]
    have hsum_smul : ∀ (t : Finset (List J)) (d : List J → Polynomial ℂ),
        (∑ w ∈ t, d w • F w).sum (fun y a => a • x y) =
          ∑ w ∈ t, (d w • F w).sum (fun y a => a • x y) := by
      intro t d
      induction t using Finset.induction with
      | empty => simp
      | insert w t hw ih =>
          rw [Finset.sum_insert hw, Finset.sum_insert hw]
          rw [Finsupp.sum_add_index' (h := fun y a => a • x y)
            (fun y => by simp) (fun y a b => by rw [add_smul])]
          rw [ih]
    have hsmul_sum : ∀ (c0 : Polynomial ℂ) (G0 : (List (Fin N)) →₀ Polynomial ℂ),
        (c0 • G0).sum (fun y a => a • x y) =
          ∑ y ∈ G0.support, (c0 * G0 y) • x y := by
      intro c0 G0
      rw [Finsupp.sum_smul_index (h := fun y a => a • x y) (by intro y; simp)]
      rw [Finsupp.sum]
    calc
      (∑ w ∈ s, c w • F w).sum (fun y a => a • x y)
          = ∑ w ∈ s, (c w • F w).sum (fun y a => a • x y) := hsum_smul s c
      _ = ∑ w ∈ s, ∑ y ∈ (F w).support, (c w * F w y) • x y := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hsmul_sum]
      _ = ∑ y ∈ s.biUnion (fun w => (F w).support),
            (∑ w ∈ s, c w * F w y) • x y := by
            symm
            calc
              ∑ y ∈ s.biUnion (fun w => (F w).support),
                    (∑ w ∈ s, c w * F w y) • x y
                  = ∑ y ∈ s.biUnion (fun w => (F w).support),
                      ∑ w ∈ s, (c w * F w y) • x y := by
                    apply Finset.sum_congr rfl
                    intro y _
                    rw [Finset.sum_smul]
              _ = ∑ w ∈ s, ∑ y ∈ s.biUnion (fun w => (F w).support),
                      (c w * F w y) • x y := by
                    rw [Finset.sum_comm]
              _ = ∑ w ∈ s, ∑ y ∈ (F w).support, (c w * F w y) • x y := by
                    apply Finset.sum_congr rfl
                    intro w hw
                    symm
                    apply Finset.sum_subset
                    · intro y hy
                      exact Finset.mem_biUnion.mpr ⟨w, hw, hy⟩
                    · intro y hyS hynot
                      have hzero : F w y = 0 := Finsupp.notMem_support_iff.mp hynot
                      simp [hzero]
  by_cases hdm : d = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hdm
    have hcoeff00 : coeff (0 : D) (0 : J →₀ ℕ) = fun i : ℤ => if i = 0 then v else 0 := by
      funext i
      dsimp only [coeff]
      by_cases hi0 : i = 0
      · rw [hi0, if_pos rfl, genusZeroFundamentalSolution_zero]
        simp
      · simp only [if_neg hi0]
        by_cases hineg : i < 0
        · simp only [if_pos hineg]
          have hpos : 0 < (-i).toNat := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hk, genusZeroFundamentalSolution_succ]
          simp only [if_pos (show (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 from ⟨rfl, rfl⟩)]
          rfl
        · simp only [if_neg hineg]
    have hw00 : BorelLoopExpansionAtInfinity Wpt ℂ w
        (fun i : ℤ => if i = 0 then v else 0) := by
      rw [hcoeff00] at hw
      exact hw
    have hcoeff_fun : ∀ (a : Fin N) (i : ℤ),
        (if i = 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) 0
         else if i < 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) (-i).toNat
         else 0) = if i = 0 then basisHT a else 0 := by
      intro a i
      by_cases hi0 : i = 0
      · rw [hi0, if_pos rfl, genusZeroFundamentalSolution_zero]
        simp
      · simp only [if_neg hi0]
        by_cases hineg : i < 0
        · simp only [if_pos hineg]
          have hpos : 0 < (-i).toNat := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hk, genusZeroFundamentalSolution_succ]
          simp only [if_pos (show (0 : D) = 0 ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 from ⟨rfl, rfl⟩)]
          rfl
        · simp only [if_neg hineg]
    have hstd : ∀ a : Fin N, ∃ fa : LocalizedBorelLoopCohomology Wpt ℂ,
        MasterBorelTangentCoefficient X I g 0 fa ∧
        BorelLoopExpansionAtInfinity Wpt ℂ fa
          (fun i : ℤ => if i = 0 then basisHT a else 0) := by
      intro a
      obtain ⟨fa, hfa_exp, -⟩ := masterRationalityPoleSupport X I r hr codimension g B cor hB
        stdBulk stdBulkOdd (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ)
      have hfun : (fun i : ℤ =>
          if i = 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) 0
          else if i < 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) (-i).toNat
          else 0) = fun i : ℤ => if i = 0 then basisHT a else 0 :=
        funext (hcoeff_fun a)
      rw [hfun] at hfa_exp
      have hno0 : ∀ b ∈ (0 : Fin N →₀ ℕ).support, stdOdd b = true → (0 : Fin N →₀ ℕ) b ≤ 1 := by
        intro b hb
        simp at hb
      have hMaster : MasterBorelTangentCoefficient X I g (0 : D) fa := by
        refine masterBorelTangentCoefficient_of_stdAtom X I g ω frame one hone B cor hB a 0 0 hno0 fa ?_
        dsimp only
        rw [Finsupp.mapDomain_zero]
        have hEq : (fun i : ℤ =>
            if i = 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) 0
            else if i < 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) (-i).toNat
            else 0) = fun i : ℤ => if i = 0 then basisHT a else 0 :=
          funext (hcoeff_fun a)
        have hEq' : (fun i : ℤ =>
            if i = 0 then genusZeroFundamentalSolution B
              (fun j => ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) • (frame.basis (ofLex j).1 : HT))
              (fun j => decide (frame.degree (ofLex j).1 % 2 = 1)) cor (frame.basis a)
              (decide (frame.degree a % 2 = 1)) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) 0
            else if i < 0 then genusZeroFundamentalSolution B
              (fun j => ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) • (frame.basis (ofLex j).1 : HT))
              (fun j => decide (frame.degree (ofLex j).1 % 2 = 1)) cor (frame.basis a)
              (decide (frame.degree a % 2 = 1)) (0 : D) (0 : (Fin N ×ₗ ℕ) →₀ ℕ) (-i).toNat
            else 0) = fun i : ℤ => if i = 0 then basisHT a else 0 := by
          funext i
          exact hcoeff_fun a i
        rw [hEq']
        exact hfa_exp
      exact ⟨fa, hMaster, hfa_exp⟩
    let fa : Fin N → LocalizedBorelLoopCohomology Wpt ℂ := fun a => Classical.choose (hstd a)
    have hfa_master : ∀ a, MasterBorelTangentCoefficient X I g 0 (fa a) :=
      fun a => (Classical.choose_spec (hstd a)).1
    have hfa_exp : ∀ a, BorelLoopExpansionAtInfinity Wpt ℂ (fa a)
        (fun i : ℤ => if i = 0 then basisHT a else 0) :=
      fun a => (Classical.choose_spec (hstd a)).2
    let P : Fin N → Polynomial ℂ := fun a => basisHT.repr v a
    let RHS : LocalizedBorelLoopCohomology Wpt ℂ :=
      ∑ a : Fin N, Polynomial.aeval (localizedLambda Wpt) (P a) * fa a
    have hRHS_exp : BorelLoopExpansionAtInfinity Wpt ℂ RHS
        (fun k : ℤ => if k = 0 then v else 0) := by
      have hsum_exp := borelLoopExpansionAtInfinity_sum Wpt ℂ Finset.univ
        (fun a => Polynomial.aeval (localizedLambda Wpt) (P a) * fa a)
        (fun a k => Polynomial.aeval (borelLambda Wpt ℂ) (P a) *
          (if k = 0 then basisHT a else 0))
        (by
          intro a _
          exact borelLoopExpansionAtInfinity_aeval_localizedLambda Wpt (P a) (hfa_exp a))
      have hseq_eq : (fun k : ℤ => ∑ a : Fin N,
          Polynomial.aeval (borelLambda Wpt ℂ) (P a) *
            (if k = 0 then basisHT a else 0)) =
          fun k : ℤ => if k = 0 then v else 0 := by
        funext k
        by_cases hk : k = 0
        · subst k
          simp only [if_true]
          rw [← basisHT.sum_repr v]
          apply Finset.sum_congr rfl
          intro a _
          rw [← atom_smul (Z := Wpt) (P a) (basisHT a)]
        · simp [hk]
      rw [hseq_eq] at hsum_exp
      exact hsum_exp
    have hw_eq : w = RHS :=
      borelLoopExpansionAtInfinity_eq_of_same (Y := Wpt) (R := ℂ) hw00 hRHS_exp
    refine ⟨Fin N, Finset.univ, P, fa, ?_, ?_⟩
    · intro alpha _
      exact hfa_master alpha
    · exact hw_eq
  · by_cases hrepeat : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
    · have hmne : m ≠ 0 := by
        intro h0
        obtain ⟨j, hj, -⟩ := hrepeat
        rw [h0] at hj
        simp at hj
      have hzero : coeff d m = fun _ : ℤ => 0 := by
        funext i
        dsimp only [coeff]
        by_cases hi0 : i = 0
        · rw [hi0, if_pos rfl, genusZeroFundamentalSolution_zero]
          rw [if_neg (fun h => hmne h.2)]
        · rw [if_neg hi0]
          by_cases hineg : i < 0
          · rw [if_pos hineg]
            have hpos : 0 < (-i).toNat := by omega
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            rw [hk, genusZeroFundamentalSolution_succ]
            rw [if_neg (fun h => hmne h.2)]
            have hdbc : descendantBulkCoefficient odd m
                (fun word => cor d k (v :: word.map bulk)) = 0 :=
              descendantBulkCoefficient_of_repeated odd m _ hrepeat
            rw [hdbc]
            simp
          · rw [if_neg hineg]
      have hw0 : BorelLoopExpansionAtInfinity Wpt ℂ w (fun _ : ℤ => 0) := by
        rw [hzero] at hw
        exact hw
      have hw_eq0 : w = 0 :=
        borelLoopExpansionAtInfinity_eq_of_same (Y := Wpt) (R := ℂ) hw0
          (borelLoopExpansionAtInfinity_zero Wpt ℂ)
      refine ⟨Fin 0, ∅, fun _ => 0, fun _ => 0, ?_, ?_⟩
      · intro alpha h
        simp at h
      · rw [hw_eq0]
        simp
    · -- Case 3: no repeated odd coordinate and (d, m) ≠ (0, 0)
      let hv : Fin N →₀ Polynomial ℂ := basisHT.repr v
      let bc : J → Fin N →₀ Polynomial ℂ := fun j => basisHT.repr (bulk j)
      have hv_repr : v = hv.sum (fun a c => c • basisHT a) := repr_eq_finsupp v
      have hbc_repr : ∀ j, bulk j = (bc j).sum (fun i c => c • basisHT i) :=
        fun j => repr_eq_finsupp (bulk j)
      let mWords : Finset (List J) := (Finsupp.toMultiset m).toList.permutations.toFinset
      let coeffWord : List J → Polynomial ℂ := fun word =>
        algebraMap ℚ (Polynomial ℂ)
          ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
            ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
              ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
                monomialInversionCount odd word)))
      let sign0 : Polynomial ℂ := (-1 : Polynomial ℂ) ^
        (if vOdd then (Finsupp.toMultiset m).toList.countP odd else 0)
      let S_words : Finset (List (Fin N)) :=
        mWords.biUnion (fun w => (expandBasisWord bc w).support)
      let C1 : Fin N → List (Fin N) → Polynomial ℂ := fun a y =>
        hv a * sign0 * ∑ w ∈ mWords, coeffWord w * (expandBasisWord bc w) y
      have hcoeff_neg : ∀ (i : ℤ), i < 0 →
          coeff d m i =
            ∑ a ∈ hv.support, ∑ y ∈ S_words,
              C1 a y • B.symm (cor d (((-i).toNat) - 1) (basisHT a :: y.map basisHT)) := by
        intro i hi
        let k : ℕ := ((-i).toNat) - 1
        have hk : (-i).toNat = k + 1 := by
          dsimp only [k]
          have hpos : 0 < (-i).toNat := by omega
          omega
        dsimp only [coeff]
        simp only [if_neg (by omega : i ≠ 0), if_pos hi]
        rw [hk]
        have hk' : k + 1 - 1 = k := by omega
        rw [hk']
        rw [hv_repr]
        rw [genusZeroFundamentalSolution_succ_basis_expand (Z := Wpt) (N := N) (J := J) (D := D)
          B bulk odd cor hadd hsmul basisHT bc hbc_repr hv vOdd d m k hdm hrepeat]
        have hInner : ∀ (a : Fin N),
            B.symm ((∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
                algebraMap ℚ (Polynomial ℂ)
                  ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
                    ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
                      ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
                        monomialInversionCount odd w))) • expandBasisWord bc w).sum
              (fun y c' => c' • cor d k (basisHT a :: y.map basisHT))) =
              ∑ y ∈ S_words,
                (∑ w ∈ mWords, coeffWord w * (expandBasisWord bc w) y) •
                  B.symm (cor d k (basisHT a :: y.map basisHT)) := by
          intro a
          have h := h_comb (M := Module.Dual A HT)
            (Finsupp.toMultiset m).toList.permutations.toFinset
            (fun w => expandBasisWord bc w)
            (fun word => algebraMap ℚ (Polynomial ℂ)
              ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
                ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
                  ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
                    monomialInversionCount odd word))))
            (fun y => cor d k (basisHT a :: y.map basisHT))
          rw [h, map_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [map_smul]
        rw [Finsupp.sum]
        apply Finset.sum_congr rfl
        intro a ha
        refine (congrArg (fun z => hv a • (sign0 • z)) (hInner a)).trans ?_
        rw [smul_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [smul_smul]
      let iota : Fin N → (Fin N ×ₗ ℕ) := fun b => toLex (b, (0 : ℕ))
      have hmono : StrictMono iota := by
        intro a b hab
        rw [Prod.Lex.toLex_lt_toLex]
        exact Or.inl hab
      let my : List (Fin N) → Fin N →₀ ℕ := fun y => ((y : Multiset (Fin N)).toFinsupp)
      let myT : List (Fin N) → (Fin N ×ₗ ℕ) →₀ ℕ := fun y => Finsupp.mapDomain iota (my y)
      let sgn : Fin N → List (Fin N) → Polynomial ℂ := fun a y =>
        (-1 : Polynomial ℂ) ^
          (if stdOdd a then (myT y).toMultiset.toList.countP stdBulkOdd else 0)
      let Pcoef : Fin N → List (Fin N) → Polynomial ℂ := fun a y =>
        C1 a y * basisWordScalar frame.degree y * sgn a y
      let S_good : Finset (List (Fin N)) :=
        S_words.filter (fun y => ¬ ∃ b ∈ (my y).support, stdOdd b = true ∧ 1 < my y b)
      have hlen_mem : ∀ {y : List (Fin N)}, y ∈ S_words →
          y.length = (Finsupp.toMultiset m).toList.length := by
        intro y hy
        dsimp only [S_words] at hy
        rw [Finset.mem_biUnion] at hy
        obtain ⟨w, hw, hysup⟩ := hy
        dsimp only [mWords] at hw
        rw [List.mem_toFinset, List.mem_permutations] at hw
        rw [expandBasisWord_support_length bc hysup, hw.length_eq]
      have hmap_iota : ∀ (v : Fin N →₀ ℕ) (b : Fin N),
          Finsupp.mapDomain iota v (iota b) = v b := by
        intro v b
        dsimp only [iota]
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        by_cases hb : b ∈ v.support
        · rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hne
            have hne' : toLex (b, (0 : ℕ)) ≠ toLex (a, (0 : ℕ)) := by
              intro h
              have hba : b = a := congrArg Prod.fst (ofLex.injective h)
              exact hne hba.symm
            exact Finsupp.single_eq_of_ne (a := toLex (a, (0 : ℕ)))
              (a' := toLex (b, (0 : ℕ))) (b := v a) hne'
          · intro hb'; exact (hb' hb).elim
        · have h0 : v b = 0 := Finsupp.notMem_support_iff.mp hb
          rw [h0]
          exact Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ b := fun h => hb (h ▸ ha)
            have hne' : toLex (b, (0 : ℕ)) ≠ toLex (a, (0 : ℕ)) := by
              intro h
              have hba : b = a := congrArg Prod.fst (ofLex.injective h)
              exact hne hba.symm
            exact Finsupp.single_eq_of_ne (a := toLex (a, (0 : ℕ)))
              (a' := toLex (b, (0 : ℕ))) (b := v a) hne')
      have hmuT_zero : ∀ {y : List (Fin N)},
          myT y = 0 → y.length = 0 := by
        intro y hzero
        have hf : my y = 0 := by
          apply Finsupp.ext
          intro b
          have hval := hmap_iota (my y) b
          dsimp only [myT] at hzero
          rw [hzero] at hval
          simpa using hval.symm
        have hM : (y : Multiset (Fin N)) = 0 := by
          rw [← Multiset.toFinsupp_toMultiset (s := (y : Multiset (Fin N)))]
          dsimp only [my] at hf
          rw [hf]
          simp
        have hlen : y.length = Multiset.card (y : Multiset (Fin N)) := rfl
        rw [hlen, hM]
        simp
      have hnotdm_y : ∀ {y : List (Fin N)}, y ∈ S_words →
          ¬(d = 0 ∧ myT y = 0) := by
        intro y hy h
        have hlen0 := hmuT_zero h.2
        have hlenm := hlen_mem hy
        have hm0 : m = 0 := by
          have hcard : (Finsupp.toMultiset m).card = 0 := by
            rw [← Multiset.length_toList]
            omega
          have hM0 : Finsupp.toMultiset m = 0 := Multiset.card_eq_zero.mp hcard
          apply Finsupp.ext
          intro b
          have hcount := Finsupp.count_toMultiset m b
          rw [hM0] at hcount
          simpa using hcount.symm
        exact hdm ⟨h.1, hm0⟩
      have hmy_count : ∀ (y : List (Fin N)) (i : Fin N),
          my y i = y.countP (fun j => decide (j = i)) := by
        have hcountP_count : ∀ (l : List (Fin N)) (i : Fin N),
            Multiset.count i (l : Multiset (Fin N)) = l.countP (fun j => decide (j = i)) := by
          intro l i
          induction l with
          | nil => simp
          | cons z t ih =>
              rw [show ((z :: t : List (Fin N)) : Multiset (Fin N)) =
                  z ::ₘ (t : Multiset (Fin N)) by simp, Multiset.count_cons,
                List.countP_cons, ih]
              by_cases hzi : z = i
              · simp [hzi]
              · have hzi' : i ≠ z := fun h => hzi h.symm
                simp [hzi, hzi']
        intro y i
        dsimp only [my]
        rw [Multiset.toFinsupp_apply]
        exact hcountP_count y i
      have hsym_eval : ∀ (k : ℕ) (pre : List HT) (x y : HT) (post : List HT) (p q : ℕ),
          PureDegree p x → PureDegree q y →
          cor d k (pre ++ x :: y :: post) = ((-1 : Polynomial ℂ) ^ (p * q)) •
            cor d k (pre ++ y :: x :: post) := by
        intro k pre x y post p q hp hq
        exact hsym d k pre post x y p q hp hq
      have hevalDBC : ∀ (a : Fin N) (y : List (Fin N)) (k : ℕ),
          cor d k (basisHT a :: y.map basisHT) =
            basisWordScalar frame.degree y •
              descendantBulkCoefficient (basisOdd frame.degree) (my y)
                (fun z => cor d k (basisHT a :: z.map basisHT)) := by
        intro a y k
        have h := eval_basisWord_eq_smul_DBC (Z := Wpt) (basis := basisHT) (degree := frame.degree)
          frame.homogeneous (fun L => cor d k L) (hsym_eval k) [basisHT a] y
        simpa only [List.singleton_append, my] using h
      have hbad_zero : ∀ (a : Fin N) {y : List (Fin N)} (k : ℕ),
          y ∈ S_words → y ∉ S_good → cor d k (basisHT a :: y.map basisHT) = 0 := by
        intro a y k hyS hyGood
        have hprop : ∃ b ∈ (my y).support, stdOdd b = true ∧ 1 < my y b := by
          by_contra hnone
          apply hyGood
          dsimp only [S_good]
          rw [Finset.mem_filter]
          exact ⟨hyS, hnone⟩
        obtain ⟨b, hb, hodd, hgt⟩ := hprop
        have hcnt : 2 ≤ y.countP (fun j => decide (j = b)) := by
          rw [← hmy_count y b]
          omega
        have hodddeg : Odd (frame.degree b) := by
          have h := hodd
          dsimp only [stdOdd] at h
          exact Nat.odd_iff.mpr (of_decide_eq_true h)
        have hzero := eval_basisWord_eq_zero_of_repeated_odd (Z := Wpt) basisHT frame.degree
          frame.homogeneous (fun L => cor d k L) (hsym_eval k) [basisHT a] b y hodddeg hcnt
        simpa only [List.singleton_append] using hzero
      have hterm : ∀ (a : Fin N) (y : List (Fin N)) (k : ℕ),
          y ∈ S_good →
          C1 a y • B.symm (cor d k (basisHT a :: y.map basisHT)) =
            Pcoef a y • genusZeroFundamentalSolution B stdBulk stdBulkOdd cor
              (basisHT a) (stdOdd a) d (myT y) (k + 1) := by
        intro a y k hy
        have hyS : y ∈ S_words := (Finset.mem_filter.mp hy).1
        have hn : ¬(d = 0 ∧ myT y = 0) := hnotdm_y hyS
        have hstd_iota : ∀ b : Fin N, stdBulk (iota b) = basisHT b := by
          intro b
          dsimp only [stdBulk, iota]
          simp
        have hmap_std : ∀ z : List (Fin N), (z.map iota).map stdBulk = z.map basisHT := by
          intro z
          induction z with
          | nil => simp
          | cons b t ih => simp [hstd_iota b, ih]
        have hodd_comp : (stdBulkOdd ∘ iota) = basisOdd frame.degree := by
          funext b
          simp only [Function.comp_apply, stdBulkOdd, stdOdd, iota]
          rw [basisOdd_apply]
          rfl
        have hdual_map :
            descendantBulkCoefficient (basisOdd frame.degree) (my y)
              (fun z => cor d k (basisHT a :: z.map basisHT)) =
            descendantBulkCoefficient stdBulkOdd (myT y)
              (fun w => cor d k (basisHT a :: w.map stdBulk)) := by
          have h := descendantBulkCoefficient_mapDomain_strictMono
            (L := Fin N) (J := Fin N ×ₗ ℕ) (R := Module.Dual A HT)
            iota hmono stdBulkOdd (my y)
            (fun w => cor d k (basisHT a :: w.map stdBulk))
          have hfun : (fun w : List (Fin N) =>
              (fun w' => cor d k (basisHT a :: w'.map stdBulk)) (w.map iota)) =
              fun w => cor d k (basisHT a :: w.map basisHT) := by
            funext w
            dsimp only
            rw [hmap_std w]
          rw [hodd_comp, hfun] at h
          exact h.symm
        have hsgn_sq : sgn a y * sgn a y = 1 := by
          dsimp only [sgn]
          rw [← mul_pow]
          norm_num
        have hgen_eq :
            genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) d (myT y) (k + 1) =
              sgn a y • B.symm (descendantBulkCoefficient stdBulkOdd (myT y)
                (fun w => cor d k (basisHT a :: w.map stdBulk))) := by
          rw [genusZeroFundamentalSolution_succ, if_neg (fun h => hn h)]
        have hBsymm :
            B.symm (descendantBulkCoefficient (basisOdd frame.degree) (my y)
              (fun z => cor d k (basisHT a :: z.map basisHT))) =
            sgn a y • genusZeroFundamentalSolution B stdBulk stdBulkOdd cor
              (basisHT a) (stdOdd a) d (myT y) (k + 1) := by
          rw [hdual_map, hgen_eq, smul_smul, hsgn_sq, one_smul]
        rw [hevalDBC a y k]
        rw [map_smul]
        rw [hBsymm]
        dsimp only [Pcoef]
        rw [smul_smul, smul_smul]
      have hdouble : ∀ (i : ℤ), i < 0 →
          coeff d m i =
            ∑ a ∈ hv.support, ∑ y ∈ S_good,
              Pcoef a y • genusZeroFundamentalSolution B stdBulk stdBulkOdd cor
                (basisHT a) (stdOdd a) d (myT y) ((-i).toNat) := by
        intro i hi
        have hpos : 0 < (-i).toNat := by omega
        have hz : (-i).toNat = ((-i).toNat - 1) + 1 := by omega
        rw [hcoeff_neg i hi]
        calc
          ∑ a ∈ hv.support, ∑ y ∈ S_words,
              C1 a y • B.symm (cor d ((-i).toNat - 1) (basisHT a :: y.map basisHT))
              = ∑ a ∈ hv.support, ∑ y ∈ S_good,
                  C1 a y • B.symm (cor d ((-i).toNat - 1) (basisHT a :: y.map basisHT)) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [← Finset.sum_subset (Finset.filter_subset _ S_words)
                      (fun y hyS hyNot => by
                        have hzero := hbad_zero a ((-i).toNat - 1) hyS hyNot
                        rw [hzero]
                        simp)]
          _ = ∑ a ∈ hv.support, ∑ y ∈ S_good,
                Pcoef a y • genusZeroFundamentalSolution B stdBulk stdBulkOdd cor
                  (basisHT a) (stdOdd a) d (myT y) ((-i).toNat) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    apply Finset.sum_congr rfl
                    intro y hy
                    rw [hterm a y ((-i).toNat - 1) hy, ← hz]
      let seqfun : Fin N → List (Fin N) → ℤ → HT := fun a y i =>
        if i = 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) d (myT y) 0
        else if i < 0 then genusZeroFundamentalSolution B stdBulk stdBulkOdd cor (basisHT a) (stdOdd a) d (myT y) (-i).toNat
        else 0
      have hseq_zero : ∀ (a : Fin N) (y : List (Fin N)), y ∈ S_good →
          ∀ (k : ℤ), 0 ≤ k → seqfun a y k = 0 := by
        intro a y hy k hk
        have hyS : y ∈ S_words := (Finset.mem_filter.mp hy).1
        have hn : ¬(d = 0 ∧ myT y = 0) := hnotdm_y hyS
        dsimp only [seqfun]
        by_cases hk0 : k = 0
        · rw [hk0, if_pos rfl, genusZeroFundamentalSolution_zero]
          rw [if_neg (fun h => hn h)]
        · rw [if_neg hk0, if_neg (by omega : ¬ k < 0)]
      have hcoeff_nonneg : ∀ k : ℤ, 0 ≤ k → coeff d m k = 0 := by
        intro k hk
        dsimp only [coeff]
        by_cases hk0 : k = 0
        · rw [hk0, if_pos rfl, genusZeroFundamentalSolution_zero]
          rw [if_neg (fun h => hdm h)]
        · rw [if_neg hk0, if_neg (by omega : ¬ k < 0)]
      have hex : ∀ (a : Fin N) (y : List (Fin N)), y ∈ S_good →
          ∃ fa : LocalizedBorelLoopCohomology Wpt ℂ,
            MasterBorelTangentCoefficient X I g d fa ∧
            BorelLoopExpansionAtInfinity Wpt ℂ fa (seqfun a y) := by
        intro a y hy
        have hyS : y ∈ S_words := (Finset.mem_filter.mp hy).1
        have hgood : ¬∃ b ∈ (my y).support, stdOdd b = true ∧ 1 < my y b :=
          (Finset.mem_filter.mp hy).2
        obtain ⟨fa, hfa_exp, -⟩ := masterRationalityPoleSupport X I r hr codimension g B cor hB
          stdBulk stdBulkOdd (basisHT a) (stdOdd a) d (myT y)
        have hfa_exp' : BorelLoopExpansionAtInfinity Wpt ℂ fa (seqfun a y) := by
          simpa only [seqfun] using hfa_exp
        have hno : ∀ b ∈ (my y).support, stdOdd b = true → my y b ≤ 1 := by
          intro b hb hodd
          by_contra hle
          exact hgood ⟨b, hb, hodd, by omega⟩
        have hMaster : MasterBorelTangentCoefficient X I g d fa := by
          refine masterBorelTangentCoefficient_of_stdAtom X I g ω frame one hone B cor hB a d (my y) hno fa ?_
          dsimp only
          change BorelLoopExpansionAtInfinity Wpt ℂ fa (seqfun a y)
          exact hfa_exp'
        exact ⟨fa, hMaster, hfa_exp'⟩
      let Psum : Fin N × List (Fin N) → Polynomial ℂ := fun α => Pcoef α.1 α.2
      let fchoose : Fin N × List (Fin N) → LocalizedBorelLoopCohomology Wpt ℂ :=
        fun α => if h : α.2 ∈ S_good then Classical.choose (hex α.1 α.2 h) else 0
      have hf_spec : ∀ α ∈ hv.support ×ˢ S_good,
          MasterBorelTangentCoefficient X I g d (fchoose α) ∧
          BorelLoopExpansionAtInfinity Wpt ℂ (fchoose α) (seqfun α.1 α.2) := by
        intro α hα
        obtain ⟨ha, hy⟩ := Finset.mem_product.mp hα
        have h2 : α.2 ∈ S_good := hy
        dsimp only [fchoose]
        rw [dif_pos h2]
        exact Classical.choose_spec (hex α.1 α.2 h2)
      have hsum_exp : BorelLoopExpansionAtInfinity Wpt ℂ
          (∑ α ∈ hv.support ×ˢ S_good,
            Polynomial.aeval (localizedLambda Wpt) (Psum α) * fchoose α)
          (fun k : ℤ => ∑ α ∈ hv.support ×ˢ S_good,
            Polynomial.aeval (borelLambda Wpt ℂ) (Psum α) * seqfun α.1 α.2 k) := by
        refine borelLoopExpansionAtInfinity_sum Wpt ℂ (hv.support ×ˢ S_good)
          (fun α => Polynomial.aeval (localizedLambda Wpt) (Psum α) * fchoose α)
          (fun α k => Polynomial.aeval (borelLambda Wpt ℂ) (Psum α) * seqfun α.1 α.2 k) ?_
        intro α hα
        exact borelLoopExpansionAtInfinity_aeval_localizedLambda Wpt (Psum α) (hf_spec α hα).2
      have hseq_eq : (fun k : ℤ => ∑ α ∈ hv.support ×ˢ S_good,
          Polynomial.aeval (borelLambda Wpt ℂ) (Psum α) * seqfun α.1 α.2 k) = coeff d m := by
        funext k
        by_cases hk : k < 0
        · rw [hdouble k hk]
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro y hy
          dsimp only [Psum, seqfun]
          rw [if_neg (by omega : k ≠ 0), if_pos hk]
          rw [← atom_smul (Z := Wpt) (Pcoef a y)
            (genusZeroFundamentalSolution B stdBulk stdBulkOdd cor
              (basisHT a) (stdOdd a) d (myT y) (-k).toNat)]
        · have hk0 : 0 ≤ k := le_of_not_gt hk
          rw [hcoeff_nonneg k hk0]
          apply Finset.sum_eq_zero
          intro α hα
          obtain ⟨ha, hy⟩ := Finset.mem_product.mp hα
          rw [hseq_zero α.1 α.2 hy k hk0, mul_zero]
      have hw_eq : w = ∑ α ∈ hv.support ×ˢ S_good,
          Polynomial.aeval (localizedLambda Wpt) (Psum α) * fchoose α := by
        rw [hseq_eq] at hsum_exp
        exact borelLoopExpansionAtInfinity_eq_of_same (Y := Wpt) (R := ℂ) hw hsum_exp
      refine ⟨Fin N × List (Fin N), hv.support ×ˢ S_good, Psum, fchoose, ?_, hw_eq⟩
      intro α hα
      exact (hf_spec α hα).1

end HodgeAtoms
