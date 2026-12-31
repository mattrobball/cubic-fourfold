module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.scalar_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.package_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.target_weight.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.target_independent

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Coeff[" X "," I "," r "," hr "," hcodim "," model "," g "," ω "," ℓX "," hℓX "," ℓXt "," hℓXt "," d "]" =>
  (blowupCoefficientRings (K := ℂ) ℂ (SmoothProjectiveComplexVariety.over X) I r hr hcodim
    model g ω ℓX hℓX ℓXt hℓXt d).2.2.2.1

attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp
  blowupTargetCompletion equivariantCurveLattice
  coneBulkCoefficient

/-- In an admissible presentation of the common coefficient algebra, a homogeneous series of the
blowup target satisfies the scalar Euler equation. The presentation and the target may use
different degeneration geometries. -/
theorem finiteSlice_presented_scalar
    {X Z : SmoothProjectiveComplexVariety} {I : X.scheme.IdealSheafData}
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    {eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom)}
    {r : ℕ} {hr : 2 ≤ r}
    {hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)}
    {model model' : Σ T : Grp (Over S), ModObj T.X Pline}
    {g₀ : degenerationGeometry X.over I model} (g : degenerationGeometry X.over I model')
    {ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp}
    {N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r}
    {hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj)}
    {AZ : InvertibleSheaf Z.scheme} {hAZ : IsAmple Z.scheme AZ}
    {L : ℕ} {φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n))}
    {e : Fin (L + 1) → ℕ} {hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a}
    {hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over)))}
    {d : {a : ℕ // 0 < a} → ℕ}
    {j : Fin (L + 1) → {a : ℕ // 0 < a}} {hj : Function.Injective j}
    {hd : ∀ i, d (j i) = e i}
    {ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ}
    {hℓX : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.2.1,
      x ≠ 0 → 0 < ℓX x}
    {ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ}
    {hℓXt : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.2.2,
      x ≠ 0 → 0 < ℓXt x}
    {τ : TopologicalSpace Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d]}
    {z a : Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d]}
    {Q : (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.1 →
      Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d]}
    {b : {k : ℕ // 0 < k} → Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d]}
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim model g₀ ω N hN AZ hAZ L φ e
      hφ hunit d j hj hd ℓX hℓX ℓXt hℓXt τ z a Q b)
    (ops : LaurentConeBulkOperators Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d]
      (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.1 d z a Q b)
    (χ : (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.1 →+ ℂ) (w : ℂ)
    (hw : w = ((if Even (r : ℤ) then -2 else -1 : ℤ) : ℂ) / 2)
    (hχ : ∀ c, χ c =
      ((equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).1.2.2.2.comp
        (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g₀).2.1.1.subtype c : ℂ) / 2)
    {K : Type} [Fintype K] (ι : K ↪ {k : ℕ // 0 < k}) :
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let P := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model' g ω d
    ∀ (m : Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d] =
        coneBulkCompletedAlgebra P.2.2.2),
      (∀ t, z * t = t * z) ∧
      ∀ (W : ℤ) (y : coneBulkCompletedAlgebra P.2.2.2),
        y ∈ finiteConeBulkCompletion P.2.2.2 (Finset.univ.map ι) →
        (∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient P.2.2.2 c mb y) ≠ 0 →
          2 * (p : ℤ) + n * (if Even (r : ℤ) then -2 else -1) + P.2.1 c +
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W) →
        (ops.zEuler ((eqToIso m).toAlgEquiv.symm y) +
            ops.curveDerivation χ w ((eqToIso m).toAlgEquiv.symm y) +
            ∑ i, (1 - (d (ι i) : ℂ) / 2) •
              (b (ι i) * ops.bulkDerivative (ι i) ((eqToIso m).toAlgEquiv.symm y)) =
          ((W : ℂ) / 2) • (eqToIso m).toAlgEquiv.symm y) ∧
        ((∀ c mb p n, laur.presentation.coefficient p n
            (coneBulkCoefficient P.2.2.2 c mb y) ≠ 0 → p = 0) →
          ops.zEuler ((eqToIso m).toAlgEquiv.symm y) = 0) := by
  obtain ⟨π, laur', wt, hwt, hlaur, hample, -, -, -, hc⟩ := hpres
  have hl : laur' = blowupLaurent ℂ (r : ℤ) := hlaur
  clear hlaur
  subst hl
  have h₀ := blowupTargetCompletion_eq_of_ampleWeight X.over I r hr hcodim model g₀ ω d wt hwt
    hample
  have h₁ := h₀.symm.trans (blowupTargetCompletion_independent X I r hr hcodim g₀ g ω d)
  have hdu : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split_ifs <;> decide
  have key := laurentPackage_scalar_euler _ hdu (blowupLaurent ℂ (r : ℤ)) h₁ hc ops χ w hw hχ ι
  exact key

end HodgeAtoms
