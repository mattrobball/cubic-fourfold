module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The matrix of the finite slice, evaluated in the completed coefficient algebra for the bulk
degrees `dτ`: `E i j` is the entry in row `i` and column `j` of the comparison of the blowup with
the base and the center branches, in the Kirwan basis, and `E'` is its inverse. The entries have the
coefficients of `ΨW` (up to the sign that moves the bulk monomial past a class of the parity of
`i`), the matrix keeps the pairings, intertwines the connections and is homogeneous. The coordinate
of a vector stands to the left of the matrix entry. -/
@[blueprint "kirwan_slice_matrices"]
structure IsKirwanSliceMatrices
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Idx(ιX,ιZ,r) → OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (dτ : {n : ℕ // 0 < n} → ℕ) (τIndex : Idx(ιX,ιZ,r) ↪ {n : ℕ // 0 < n})
    (U : Idx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω),LaurentSeries ℂ))
    (ΨW : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E E' : Idx(ιX,ιZ,r) → Idx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ).2.2.2) : Prop where
  /-- Only the bulk coordinates `b_(τIndex j)` occur. -/
  mem :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    ∀ i j, E i j ∈ Aτ ∧ E' i j ∈ Aτ
  /-- The entries have the coefficients of `ΨW`. -/
  coefficient :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    ∀ (i j : K) (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
      coeffτ (E i j) β (mon n) z k = (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
        ((((ΨW i j).coeff β).coeff n).coeff k).coeff (z : ℤ)
  /-- The two matrices are inverse to each other. -/
  inverse_right :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    ∀ x : K → Rτ, (fun i => ∑ k : K, (∑ j : K, x j * E k j) * E' i k) = x
  inverse_left :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    ∀ x : K → Rτ, (fun i => ∑ k : K, (∑ j : K, x j * E' k j) * E i k) = x
  /-- The matrix keeps the pairings. -/
  isometry :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : Σ q, ιX q) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : Σ q, ιZ q) : HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    ∀ (zNeg parityτ : Rτ →ₗ[ℂ] Rτ),
      (∀ x β ν z k, coeffτ (zNeg x) β ν z k = (-1 : ℂ) ^ z * coeffτ x β ν z k) →
      (∀ x β ν z k, coeffτ (parityτ x) β ν z k = (-1 : ℂ) ^ ν.2.card * coeffτ x β ν z k) →
      finiteSlicePullbackIsometry (A := Rτ) (HT := HT) (HX := HX) (HC := HC) bXt φX φZ
        (fun i k => E (Sum.inl i) k)
        (fun (j : Fin (r - 1)) i k => E (Sum.inr ⟨i.1, (j, i.2)⟩) k)
        (gradedPairingExtension (A := Rτ) (ordinaryPoincarePairing Xt) zNeg parityτ)
        (gradedPairingExtension (A := Rτ) (ordinaryPoincarePairing X) zNeg parityτ)
        (gradedPairingExtension (A := Rτ) (ordinaryPoincarePairing cn.1) zNeg parityτ)
  /-- The matrix intertwines the connections at the points with the coefficients of `U`. -/
  intertwining :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    let gens := laurentConeBulkGenerators du laur target.1 target.2.1 target.2.2.1 dτ dataτ
    ∀ [TopologicalSpace Rτ]
      (opsτ : LaurentConeBulkOperators Rτ D dτ gens.1 gens.2.1 gens.2.2.1 gens.2.2.2)
      (t : K → Rτ),
      (∀ i, t i ∈ Aτ ∧ ∀ (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
        (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
        coeffτ (t i) β (mon n) z k =
          if z = 0 ∧ stride ∣ k then (((U i).coeff β).coeff n).coeff (k / stride) else 0) →
      finiteSliceActualPullbackIntertwining X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ
        gens.1 gens.2.1 gens.2.2.1 gens.2.2.2 opsτ
        (fun i k => E (Sum.inl i) k)
        (fun j i k => E (Sum.inr ⟨i.1, (j, i.2)⟩) k)
        (fun i => t (Sum.inl i)) (fun j i => t (Sum.inr ⟨i.1, (j, i.2)⟩))
  /-- The rows of the base have degree `0`. -/
  degree_base :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let laurentDegree (β : D) (k : ℤ) := lat.1.2.2.2 β.val + k * du
    let weightτ (ν : Bulkτ) : ℤ :=
      ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))
    ∀ (inp : K) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) (i : Σ q, ιX q),
      coeffτ (E (Sum.inl i) inp) β ν z k ≠ 0 →
      laurentDegree β k + weightτ ν + 2 * (z : ℤ) + (i.1 : ℤ) = (columnDegree inp : ℤ)
  /-- The rows of the center have degree `-r`. -/
  degree_center :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let stride : ℤ := if Even r then 1 else 2
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
    let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
    let dataτ := target.2.2.2
    let Rτ := coneBulkCompletedAlgebra dataτ
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
    let mon (n : K →₀ ℕ) : Bulkτ :=
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let laurentDegree (β : D) (k : ℤ) := lat.1.2.2.2 β.val + k * du
    let weightτ (ν : Bulkτ) : ℤ :=
      ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))
    ∀ (inp : K) (j : Fin (r - 1)) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) (i : Σ q, ιZ q),
      coeffτ (E (Sum.inr ⟨i.1, (j, i.2)⟩) inp) β ν z k ≠ 0 →
      laurentDegree β k + weightτ ν + 2 * (z : ℤ) + (i.1 : ℤ) = (columnDegree inp : ℤ) - (r : ℤ)

end HodgeAtoms
