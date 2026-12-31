module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.normalized_center_cone_membership
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.normalized_center_cone_membership
public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_factor_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_center_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_cone_package

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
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
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The normalized cone membership of the center follows from the superadditive pole bound of the
two factors and from the value of the ordinary fundamental solution. -/
theorem normalizedCenterConeMembership_of_bound
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame)
    (cz : Fin (r - 1) → ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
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
            (D.factors j).regular (0, k) 0 = if k = 0 then 1 else 0))
    (hval : ∀ j : Fin (r - 1),
        OrdinaryFourierSolutionValue
          (masterCenterNormalData X I r hr codimension).1
          (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
          (masterFourierNovikovExponents X I r hr codimension g).2.2
          (fun d => Complex.exp
            (hScalar r j.val *
              (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
          (fun x m => (D.factors j).primary x m -
            (if x = 0 ∧ m = 0 then
              masterCenterBranchShift X I r hr codimension j else 0))
          (D.factors j).regular (cz j)) :
      normalizedCenterConeMembership X I r hr codimension g frame.degree
        (fun j x m => (D.factors j).primary x m -
          (if x = 0 ∧ m = 0 then
            masterCenterBranchShift X I r hr codimension j else 0))
        (fun j => (D.factors j).regular) cz := by
  choose bound hb0 hsup hbs hpole _ using hbound
  obtain ⟨q, k, hq, hk, hdeg, hfib⟩ := exists_chart_center_exponents X I r hr codimension g
  unfold normalizedCenterConeMembership
  intro AZ hAZ Zc H Hq Δ change RNov grade lat QW degC L iL basisZ degreeZ clsZ hclsZ u
    hdegOne hone wt hwt hfinwt dseq jframe hjframe hdframe G F gNov dual B cor oddZ J hG hF hgr hin
    hdual hhess hrul j
  have hw := chart_center_weight_positive X I r hr codimension g wt hfinwt
  exact @exists_ordinary_cone_package Zc (smoothOfRelativeDimension_dim Zc) AZ hAZ _ _ QW degC wt
    dseq N (Classical.choice hw.2) hwt hw.1 hfinwt
    (fun q => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g q.val) jframe
    hjframe (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
    (fun a => by
      rw [hdframe a]
      push_cast
      exact sub_sub _ _ _) (bound j) (hb0 j) (hsup j)
    (masterFourierNovikovExponents X I r hr codimension g).2.2 q k hq hk (hScalar r j.val) hdeg (hpole j)
    hfib gNov
    (novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ
      hAZ).toSubring.toAddSubgroup.isUniformAddGroup
    (novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ).toSubring.instIsTopologicalRing
    hgr L iL basisZ degreeZ clsZ hclsZ u hdegOne hone G F dual B cor hG hF hin hdual
    hhess hrul _ (D.factors j).regular
    (centerFactors_shift_support X I r hr codimension g frame D j (bound j) (hb0 j) (hbs j))
    (centerFactors_shift_zero X I r hr codimension g frame D j)
    (centerFactors_primary_repr_degree X I r hr codimension g frame D j basisZ degreeZ
      fun i => ⟨clsZ i, hclsZ i⟩)
    (centerFactors_regular_repr_degree X I r hr codimension g frame D j basisZ degreeZ
      fun i => ⟨clsZ i, hclsZ i⟩) (cz j) (hval j)

end HodgeAtoms
