module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.scalar_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_scalar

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
  equivariantCurveLattice
  coneBulkCoefficient

/-- Weight bookkeeping for a parameter of degree `2 - q` with no powers of `z`. -/
private theorem finiteSlice_parameter_degree {p : ℕ} {q c n β : ℤ}
    (h : p = 0 ∧ c + n + β = 2 - q) : 2 * (p : ℤ) + n + c + β = 2 - q := by
  omega

/-- Weight bookkeeping for a matrix entry. -/
private theorem finiteSlice_entry_degree {p q c n β W : ℤ}
    (h : c + n + β + 2 * p + q = W) : 2 * p + n + c + β = W - q := by
  omega

/-- For a parameter with no powers of `z` the scalar Euler equation splits. -/
private theorem finiteSlice_parameter_scalar {A : Type} [AddCommGroup A] [Module ℂ A]
    {p : Prop} (z c x : A) {s : A} (q : ℕ)
    (h : (z + c + s = (((2 - (q : ℤ) : ℤ) : ℂ) / 2) • x) ∧ (p → z = 0)) (hp : p) :
    z = 0 ∧ c + s = (1 - (q : ℂ) / 2) • x := by
  obtain rfl := h.2 hp
  refine ⟨rfl, ?_⟩
  have e := h.1
  rw [zero_add] at e
  rw [e]
  congr 1
  push_cast
  ring

/-- In an admissible presentation, a homogeneous parameter without powers of `z` satisfies the
Euler equation without `z` derivative, and a homogeneous matrix entry satisfies it with the
difference of the column and row degrees. -/
theorem finiteSlice_presented_rows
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
    let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model' g
    let D := lat.2.1.1
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let data := (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model' g ω d).2.2.2
    let Bulk := ({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (d n)}
    let coeff (y : coneBulkCompletedAlgebra data) (β : D) (ν : Bulk) (p : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient p k (coneBulkCoefficient data β ν y)
    ∀ (m : Coeff[X,I,r,hr,hcodim,model,g₀,ω,ℓX,hℓX,ℓXt,hℓXt,d] = coneBulkCompletedAlgebra data),
      (∀ t, z * t = t * z) ∧
      (∀ (q : ℕ) (y : coneBulkCompletedAlgebra data),
        y ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
        (∀ β ν p k, coeff y β ν p k ≠ 0 → p = 0 ∧ lat.1.2.2.2 β.val + k * du +
          (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 = 2 - (q : ℤ)) →
        ops.zEuler ((eqToIso m).toAlgEquiv.symm y) = 0 ∧
        ops.curveDerivation χ w ((eqToIso m).toAlgEquiv.symm y) +
            ∑ i, (1 - (d (ι i) : ℂ) / 2) •
              (b (ι i) * ops.bulkDerivative (ι i) ((eqToIso m).toAlgEquiv.symm y)) =
          (1 - (q : ℂ) / 2) • (eqToIso m).toAlgEquiv.symm y) ∧
      ∀ (W : ℤ) (q : ℕ) (y : coneBulkCompletedAlgebra data),
        y ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
        (∀ β ν p k, coeff y β ν p k ≠ 0 → lat.1.2.2.2 β.val + k * du +
          (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 + 2 * (p : ℤ) + (q : ℤ) = W) →
        ops.zEuler ((eqToIso m).toAlgEquiv.symm y) +
            ops.curveDerivation χ w ((eqToIso m).toAlgEquiv.symm y) +
            ∑ i, (1 - (d (ι i) : ℂ) / 2) •
              (b (ι i) * ops.bulkDerivative (ι i) ((eqToIso m).toAlgEquiv.symm y)) =
          (((W : ℂ) - (q : ℂ)) / 2) • (eqToIso m).toAlgEquiv.symm y := by
  intro lat D du laur data Bulk coeff m
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨hz, hs⟩ := finiteSlice_presented_scalar g hpres ops χ w hw hχ ι m
  refine ⟨hz, fun q y hy hq => ?_, fun W q y hy hW => ?_⟩
  · have e := hs (2 - (q : ℤ)) y hy
      (fun β ν p k hn => finiteSlice_parameter_degree (hq β ν p k hn))
    exact finiteSlice_parameter_scalar _ _ _ q e (fun β ν p k hn => (hq β ν p k hn).1)
  · have e := (hs (W - (q : ℤ)) y hy
      (fun β ν p k hn => finiteSlice_entry_degree (hW β ν p k hn))).1
    rwa [Int.cast_sub, Int.cast_natCast] at e

end HodgeAtoms
