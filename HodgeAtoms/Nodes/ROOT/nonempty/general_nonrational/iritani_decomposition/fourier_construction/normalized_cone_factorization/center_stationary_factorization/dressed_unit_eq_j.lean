module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.master_center_normalized_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_normalized_transform.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series.linear_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
public import Mathlib.Order.CompleteLattice.PiLex
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The dressed unit series of the master blowup is the equivariant J-function. -/
theorem masterFourierDressedUnit_eq_jFunction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    ∀ f J : D → M → LocalizedBorelLoopCohomology F ℂ,
      MasterFourierDressedSeries X I g N frame.basis frame.degree
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ)
          else 0) f →
      MasterEquivariantJFunction X I g frame J → f = J := by
  classical
  dsimp only
  intro f J hf hJ
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let F := ComplexPoint W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let M := (Fin N ×ₗ ℕ) →₀ ℕ
  let p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ) := fun d m =>
    if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0
  let bulk (a : Fin N ×ₗ ℕ) : BorelCohomologyRing F ℂ :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let basisOdd (a : Fin N) : Bool := decide (frame.degree a % 2 = 1)
  let odd (a : Fin N ×ₗ ℕ) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  obtain ⟨ωf, Bf, corf, hgeo_f, hexp_f⟩ :=
    (masterFourierDressedSeries_iff X I g N frame.basis frame.degree p f).mp hf
  rw [masterEquivariantJFunction_def X I g frame] at hJ
  dsimp only at hJ
  obtain ⟨BJ, corJ, hgeo_J, hexp_J⟩ := hJ
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  obtain ⟨rfl, rfl⟩ := geometricBorelFundamentalSolutionInputs_unique (masterEquivariantTarget X I)
    (masterTarget_action_coordinates g) Bf BJ corf corJ hgeo_f hgeo_J
  let : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωf
  have hdeg_one : frame.degree one = 0 :=
    borelFrame_unit_degree_eq_zero F frame.basis one frame.degree hone frame.homogeneous
  have hodd_one : basisOdd one = false := by
    simp [basisOdd, hdeg_one]
  have hseq : ∀ (d : D) (m : M) (i : ℤ),
      fundamentalSolutionTangentCoefficient Bf bulk odd corf frame.basis basisOdd p d m i =
        (if i ≤ 0 then equivariantGenusZeroJFunction Bf 1 bulk odd corf d m (-i).toNat
          else 0) := by
    intro d m i
    have hgen : ∀ n : ℕ,
        genusZeroFundamentalSolution Bf bulk odd corf (frame.basis one)
            (basisOdd one) d m n =
          equivariantGenusZeroJFunction Bf 1 bulk odd corf d m n := by
      intro n
      rw [hone, hodd_one]
      cases n with
      | zero =>
          unfold genusZeroFundamentalSolution equivariantGenusZeroJFunction
          dsimp only
      | succ k =>
          unfold genusZeroFundamentalSolution equivariantGenusZeroJFunction
          dsimp only
          simp
    by_cases hodd : ∀ j : Fin N ×ₗ ℕ, odd j = true → m j ≤ 1
    · have hp0 : p = fun d' m' =>
          if d' = 0 ∧ m' = 0 then
            Finsupp.single (one, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0 := by
        funext d' m'
        by_cases h : d' = 0 ∧ m' = 0 <;> simp [p, h]
      rw [hp0, fundamentalSolutionTangentCoefficient_single Bf bulk odd corf frame.basis
        basisOdd one 0 d m i hodd]
      simp only [bulkKoszulSign_sort_get, pow_zero, one_smul, zero_sub]
      by_cases hi : i ≤ 0
      · simp [hi, hgen]
      · simp [hi]
    · have hnot := hodd
      push_neg at hnot
      obtain ⟨j, hjodd, hjnotle⟩ := hnot
      have hjgt : 1 < m j := by omega
      have hmem : j ∈ m.support :=
        Finsupp.mem_support_iff.mpr (by omega)
      have hrep : ∃ i ∈ m.support, odd i = true ∧ 1 < m i :=
        ⟨j, hmem, hjodd, hjgt⟩
      have hm0 : m ≠ 0 := by
        intro hm
        rw [hm] at hmem
        simp at hmem
      have hJzero : ∀ n : ℕ,
          equivariantGenusZeroJFunction Bf 1 bulk odd corf d m n = 0 := by
        intro n
        cases n with
        | zero =>
            unfold equivariantGenusZeroJFunction
            dsimp only
            simp [hm0]
        | succ k =>
            unfold equivariantGenusZeroJFunction
            dsimp only
            rw [ite_eq_right (by rintro ⟨-, hm⟩; exact hm0 hm)]
            rw [descendantBulkCoefficient_of_repeated odd m
              (fun word => corf d k (1 :: word.map bulk)) hrep]
            simp
      rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
        hodd]
      simp [hJzero]
  funext d m
  have hJac : BorelLoopExpansionAtInfinity F ℂ (J d m) (fun i =>
      fundamentalSolutionTangentCoefficient Bf bulk odd corf frame.basis basisOdd p d m i) := by
    refine (congrArg₂ (BorelLoopExpansionAtInfinity F ℂ) rfl ?_).mpr (hexp_J d m)
    funext i
    exact hseq d m i
  exact borelLoopExpansionAtInfinity_eq_of_same F ℂ (hexp_f d m) hJac

open scoped Classical in
/-- The center Fourier images of the dressed unit series are the Laurent coefficients of the
normalized center transforms of the equivariant J-function. -/
theorem masterFourierImages_cz_eq_normalized
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (f J : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (normalized : Fin (r - 1) → (Λ × ℤ) → M →
        LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      f = J →
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      MasterCenterNormalizedTransform X I r hr codimension g M J normalized →
      ∀ j l m z, cz j l m z = (normalized j l m).coeff z := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let M := (Fin N ×ₗ ℕ) →₀ ℕ
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let latCoord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  refine fun f J bx bt cz normalized hf hImg hNorm => ?_
  subst J
  rw [masterFourierImages_def] at hImg
  dsimp only at hImg
  obtain ⟨_, _, _, _, series₁, hseries₁, hcz⟩ := hImg
  rw [masterCenterNormalizedTransform_def] at hNorm
  dsimp only at hNorm
  obtain ⟨series₂, hseries₂, hnormalized⟩ := hNorm
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  have hseries_eq : series₁ = series₂ := by
    funext d m
    exact centerInverseLambdaExpansion_unique FZ
      ((masterBorelRestrictionHom X.over I g) (f d m)).2.1
      (series₁ d m) (series₂ d m) (hseries₁ d m) (hseries₂ d m)
  rw [← hseries_eq] at hnormalized
  intro j l m z
  have hcoeff_finsum :
      ∀ (Q : D → LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
        (Function.support Q).Finite →
        (∑ᶠ d, Q d).coeff z = ∑ᶠ d, (Q d).coeff z := by
    intro Q hQ
    have hQc : Function.support (fun d => (Q d).coeff z) ⊆
        ↑(hQ.toFinset) := by
      intro d hd
      exact (Set.Finite.mem_toFinset hQ).mpr (fun h0 => hd (by simp [h0]))
    have hQsub : Function.support Q ⊆ ↑(hQ.toFinset) := by
      intro d hd
      exact (Set.Finite.mem_toFinset hQ).mpr hd
    rw [finsum_eq_sum_of_support_subset Q hQsub,
      finsum_eq_sum_of_support_subset (fun d => (Q d).coeff z) hQc]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  obtain ⟨hQfin, hnorm_eq⟩ := hnormalized j l m
  obtain ⟨_, hcz_eq⟩ := hcz j l m z
  let Q : D → LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) :=
    fun d => if latCoord d = l.1 then
      (masterCenterChernGaussian X I r hr codimension j (series₁ d m)).coeff l.2 else 0
  calc
    cz j l m z =
        ∑ᶠ d, (if latCoord d = l.1 then
          ((masterCenterChernGaussian X I r hr codimension j (series₁ d m)).coeff l.2).coeff z
          else 0) := hcz_eq
    _ = ∑ᶠ d, (Q d).coeff z := by
      apply finsum_congr
      intro d
      simp only [Q]
      split_ifs <;> simp
    _ = (∑ᶠ d, Q d).coeff z := (hcoeff_finsum Q hQfin).symm
    _ = (normalized j l m).coeff z := by
      rw [hnorm_eq]

end HodgeAtoms
