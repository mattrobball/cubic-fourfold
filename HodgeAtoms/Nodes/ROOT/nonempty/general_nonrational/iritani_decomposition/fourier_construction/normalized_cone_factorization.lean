module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.normalized_center_cone_membership
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.fixed_divisor_factorizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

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
/-- The branchwise translated center chart factors: on branch `j`, the primary
factor `σ_j - h_j` (the `D`-primary with the branch shift `h_j` removed at the
origin) and the regular factor of `D`, as chart factors over the center variety
in the parent theorem's bulk grading. -/
private def shiftedCenterFactors (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame)
    (j : Fin (r - 1)) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Z := (masterCenterNormalData X I r hr codimension).1
    FourierChartFactors (ComplexPoint Z.over) ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (Fin N ×ₗ ℕ)
      ((lat.2.1.1 : Set _) ×ˢ (Set.univ : Set ℤ))
      (fun d => lat.1.2.2.2 d.1 - 2 * d.2)
      (fun a => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)) :=
  { primary := fun x m => (D.factors j).primary x m -
      (if x = 0 ∧ m = 0 then masterCenterBranchShift X I r hr codimension j else 0)
    regular := (D.factors j).regular
    support := by
      intro d m hd
      obtain ⟨hp, hreg⟩ := (D.factors j).support d m hd
      refine ⟨?_, hreg⟩
      have hne : ¬ (d = 0 ∧ m = 0) := by
        rintro ⟨rfl, rfl⟩
        rcases hd with hd | hd
        · exact hd (by
            rw [Set.mem_prod]
            exact ⟨AddSubmonoid.zero_mem _, Set.mem_univ _⟩)
        · obtain ⟨a, -, ha⟩ := hd
          simp at ha
      show (D.factors j).primary d m -
          (if d = 0 ∧ m = 0 then masterCenterBranchShift X I r hr codimension j else 0) = 0
      rw [ite_eq_right hne, hp, sub_self]
    primary_degree := by
      intro d m n hn
      by_cases ho : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := ho
        have hshift : ∀ n : ℕ, n ≠ 2 →
            (masterCenterBranchShift X I r hr codimension j) n = 0 := by
          intro n hn2
          rw [masterCenterBranchShift_def]
          exact DirectSum.of_eq_of_ne 2 n _ hn2
        by_cases hn2 : n = 2
        · subst hn2
          simp
        · exfalso
          apply hn2
          have hne : ((D.factors j).primary 0 0) n ≠ 0 := by
            intro h0
            apply hn
            show ((D.factors j).primary 0 0 -
                (if (0 : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) = 0 ∧
                  (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
                  masterCenterBranchShift X I r hr codimension j else 0)) n = 0
            rw [ite_eq_left (show (0 : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) = 0 ∧
                  (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 from ⟨rfl, rfl⟩),
                DirectSum.sub_apply, h0, hshift n hn2, sub_self]
          have hdeg := (D.factors j).primary_degree 0 0 n hne
          simp at hdeg
          omega
      · have hn' : ((D.factors j).primary d m) n ≠ 0 := by
          intro h0
          apply hn
          simp only [ite_eq_right ho, sub_zero]
          exact h0
        exact (D.factors j).primary_degree d m n hn'
    regular_degree := fun d m k n hn => (D.factors j).regular_degree d m k n hn }

open scoped Classical in
/-- The superadditive pole bounds for the shifted center factors, in the form
required by `GeometricFourierUnitFactorization`: the center bounds of `D` with
the shifted primary vanishing below the bound and at the origin. -/
private theorem shiftedBounds_of_center (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame)
    (hbound : ∀ j : Fin (r - 1),
      ∃ bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ,
        bound 0 0 = 0 ∧
        (∀ l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
        (∀ l m k, k < -(bound l m : ℤ) →
          ((D.factors j).primary (l, k) m -
            (if (l, k) = (0, 0) ∧ m = 0 then
              masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
          (D.factors j).regular (l, k) m = 0) ∧
        (∀ d, -(bound ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 0 : ℤ) ≤
          ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) ∧
        (∀ k : ℤ, k ≤ 0 →
          ((D.factors j).primary (0, k) 0 -
            (if (0, k) = (0, 0) ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
              masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
          (D.factors j).regular (0, k) 0 = if k = 0 then 1 else 0)) :
    ∀ j : Fin (r - 1),
      ∃ bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ,
        bound 0 0 = 0 ∧
        (∀ l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
        (∀ l m k, k < -(bound l m : ℤ) →
          (shiftedCenterFactors X I r hr codimension g frame D j).primary (l, k) m = 0 ∧
          (shiftedCenterFactors X I r hr codimension g frame D j).regular (l, k) m = 0) ∧
        (∀ d, -(bound ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 0 : ℤ) ≤
          ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) ∧
        (∀ k : ℤ, k ≤ 0 →
          (shiftedCenterFactors X I r hr codimension g frame D j).primary (0, k) 0 = 0 ∧
          (shiftedCenterFactors X I r hr codimension g frame D j).regular (0, k) 0 =
            if k = 0 then 1 else 0) := by
  intro j
  obtain ⟨bound, hb0, hs, hp, he, ho⟩ := hbound j
  refine ⟨bound, hb0, hs, fun l m k hk => hp l m k hk, he,
    fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := ho k hk
  refine ⟨?_, h2⟩
  have hcond : ((0, k) : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) = 0 ↔ (0, k) = (0, 0) := by
    simp
  show (D.factors j).primary (0, k) 0 -
      (if (0, k) = 0 ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
        masterCenterBranchShift X I r hr codimension j else 0) = 0
  simpa [hcond] using h1

open scoped Classical in
/-- The geometric Fourier transforms of the master J-function have normalized
ordinary cone coordinates. The center coordinates represent σ-h and u/q
in the divisor-translated chart. The scaled divisor transforms are chamber
cone points for `X` and `X̃`, and the normalized center point lies on the
ordinary genus-zero Givental cone of `Z` extended over an admissible
coefficient ring `R'` through which the substituted center extension factors,
with `σ_j - h_j` and `u_j/q_j - 1` topologically nilpotent there. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization"]
theorem normalizedConeFactorization (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∃ P : MasterFourierParameterSpace X I r hr codimension g (bulk degree),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P ∧
        (letI : NeZero N := ⟨fun h => Fin.elim0 (h ▸ one)⟩
         let enumerate : J ≃ {a : ℕ // 0 < a} :=
           (Equiv.prodComm (Fin N) ℕ).trans
             ((Nat.divModEquiv N).symm.trans Equiv.pnatEquivNat.symm)
         let bulkDegree (a : J) : ℕ := degree a.1 + 2 * a.2
         let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
         let CX := lat.2.1.2.1
         let Ct := lat.2.1.2.2
         let Xt := smoothCenterBlowupVariety X I r hr codimension
         let ex := masterFourierNovikovExponents X I r hr codimension g
         let Zt := (masterCenterNormalData X I r hr codimension).1
         ∃ f bx bt cz,
           MasterFourierDressedSeries X I g N b degree
                 (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : A) else 0) f ∧
             MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz ∧
             OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
               P.source.primary P.source.regular bx ∧
             OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
               P.blowup.primary P.blowup.regular bt ∧
             (∀ j, OrdinaryFourierSolutionValue Zt (bulk degree) ex.2.2
               (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
               (P.center j).primary (P.center j).regular (cz j)) ∧
             OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
               P.source.primary (fun l m => Polynomial.X * P.source.regular l m)
               (fun l m n => bx l m (n - 1)) ∧
             OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
               P.blowup.primary (fun l m => Polynomial.X * P.blowup.regular l m)
               (fun l m n => bt l m (n - 1)) ∧
             ChamberGiventalMembership X CX lat.1.2.2.2 enumerate bulkDegree ex.1
               P.source.primary P.source.regular (fun l m n => bx l m (n - 1)) ∧
             ChamberGiventalMembership Xt Ct lat.1.2.2.2 enumerate bulkDegree ex.2.1
               P.blowup.primary P.blowup.regular (fun l m n => bt l m (n - 1)) ∧
             normalizedCenterConeMembership X I r hr codimension g degree
               (fun j => (P.center j).primary) (fun j => (P.center j).regular) cz) := by
  intro F A H J bulk b one degree hone hhom
  let frame : MasterEquivariantFrame X I g N :=
    { basis := b
      degree := degree
      homogeneous := hhom }
  obtain ⟨D, f, bx, bt, cz, hDress, hImg, hBound, hSol, hCone⟩ :=
    centerStationaryFactorization X I r hr codimension g frame one hone
  obtain ⟨P0, hSrc, hBl, hAll⟩ :=
    fixedDivisorFactorizations X I r hr codimension g N b one degree hone hhom
  obtain ⟨bx0, bt0, hFX, hFt, hSX, hSXt, hSX1, hSXt1, hCX, hCXt⟩ := hAll f hDress
  have hImg0 :
      MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx0 bt0 cz := by
    rw [masterFourierImages_def] at hImg ⊢
    obtain ⟨exc0, hexc0, hbt0⟩ := hFt
    obtain ⟨_, _, _, _, series, hser, hcz⟩ := hImg
    exact ⟨exc0, hexc0, hFX, hbt0, series, hser, hcz⟩
  let P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) :=
    { source := P0.source
      blowup := P0.blowup
      center := fun j => shiftedCenterFactors X I r hr codimension g frame D j }
  have hSol' : ∀ j : Fin (r - 1), OrdinaryFourierSolutionValue
      (masterCenterNormalData X I r hr codimension).1
      (fun a => 2 - (frame.degree a.1 : ℤ) - 2 * ((a.2 : ℤ)))
      (masterFourierNovikovExponents X I r hr codimension g).2.2
      (fun d => Complex.exp (hScalar r j.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (shiftedCenterFactors X I r hr codimension g frame D j).primary
      (shiftedCenterFactors X I r hr codimension g frame D j).regular (cz j) := by
    intro j
    unfold shiftedCenterFactors
    exact hSol j
  have hCone' :
      normalizedCenterConeMembership X I r hr codimension g frame.degree
        (fun j => (shiftedCenterFactors X I r hr codimension g frame D j).primary)
        (fun j => (shiftedCenterFactors X I r hr codimension g frame D j).regular) cz := by
    unfold shiftedCenterFactors
    exact hCone
  have hBd := shiftedBounds_of_center X I r hr codimension g frame D hBound
  have hUnit : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P :=
    geometricFourierUnitFactorization_intro X I r hr codimension g N b one degree P
      hSrc hBl hBd ⟨f, bx0, bt0, cz, hDress, hImg0, hSX, hSXt, hSol'⟩
  refine ⟨P, hUnit, ?_⟩
  dsimp only
  exact ⟨f, bx0, bt0, cz, hDress, hImg0, hSX, hSXt, hSol', hSX1, hSXt1, hCX, hCXt, hCone'⟩



end HodgeAtoms
