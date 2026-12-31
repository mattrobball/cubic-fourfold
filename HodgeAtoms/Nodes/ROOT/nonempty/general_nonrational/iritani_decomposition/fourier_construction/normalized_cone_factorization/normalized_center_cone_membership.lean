module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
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
/-- For each branch `j : Fin (r - 1)`, the center cone point over a ring `R'`
(which may depend on `j`) through which the `j`-twisted substituted center
extension factors: `Q_Z^d` maps to `exp(h_j · d)` times
`Q^{ι_*d} 𝔮^{-ρ·d/(r-1)}`, with `h_j · d` the scalar `hScalar r j` times
`ρ · d` cast to `ℂ`. This is the same scalar character as in the parent
theorem's center `OrdinaryFourierSolutionValue` clause. The bulk enumeration
`jframe : Fin N ×ₗ ℕ → {a : ℕ // 0 < a}` is bijective (the source enumeration
of the bulk indices by the positive naturals), with
`dseq (jframe idx) = degree idx.1 + 2 * idx.2`. The families `v' n` and `pt n` are the
coefficients of `z ^ n`, so they are read against monomials without `z`; as `pt` is the loop of
`z M_Z^[h_j](σ_j - h_j)(u_j/q_j)`, the coefficient of `z ^ n` in `pt` is the coefficient of
`z ^ (n - 1)` in `cz`. The map `φ` is continuous in each degree and at each level separately. -/
def normalizedCenterConeMembership (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (degree : Fin N → ℕ)
    (primary : Fin (r - 1) → ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (regular : Fin (r - 1) → ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (cz : Fin (r - 1) → ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) : Prop :=
  ∀ (AZ : InvertibleSheaf (masterCenterNormalData X I r hr codimension).1.scheme)
                 (hAZ : IsAmple (masterCenterNormalData X I r hr codimension).1.scheme AZ),
               let Zc := (masterCenterNormalData X I r hr codimension).1
               letI : SmoothOfRelativeDimension (TopologicalSpace.dim Zc.over.left) Zc.over.hom :=
                 smoothOfRelativeDimension_dim Zc
               let H := OrdinaryCohomologyRing (ComplexPoint Zc.over) ℂ
               let Hq := OrdinaryCohomologyRing (ComplexPoint Zc.over) ℚ
               let Δ := effectiveNumericalCurveClasses Zc.structureMap
               let change : Hq →+ H :=
                 DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Zc.over)))
               let RNov : Type := ↥(novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ)
               letI : IsUniformAddGroup RNov :=
                 (novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ).toSubring.toAddSubgroup.isUniformAddGroup
               letI : IsTopologicalRing RNov :=
                 (novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ).toSubring.instIsTopologicalRing
               let grade := novikov_ring.actualNovikovGrading Zc.over (TopologicalSpace.dim Zc.over.left)
               let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
               let QW := lat.2.1.1
               let degC := lat.1.2.2.2.comp QW.subtype
               ∀ {Ldim : ℕ} [NeZero Ldim]
                 (basisZ : Module.Basis (Fin Ldim) ℂ
                   (⨁ j, OrdinaryPiece (ComplexPoint Zc.over) j))
                 (degreeZ : Fin Ldim → ℕ)
                 (clsZ : ∀ i, OrdinaryPiece (ComplexPoint Zc.over) (degreeZ i))
                 (hclsZ : ∀ i, basisZ i =
                   DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Zc.over)) (degreeZ i) (clsZ i))
                 (oneIndex : Fin Ldim) (hdegOne : degreeZ oneIndex = 0)
                 (_hone : basisZ oneIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Zc.over) ℂ))
                 (wt : ↥QW →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
                 (hfinwt : ∀ E : ℝ, {q | wt q < E}.Finite)
                 (dseq : {a : ℕ // 0 < a} → ℕ)
                 (jframe : (Fin N ×ₗ ℕ) → {a : ℕ // 0 < a}) (hjframe : Function.Bijective jframe)
                 (hdframe : ∀ idx, dseq (jframe idx) = degree idx.1 + 2 * idx.2)
                 (G : ∀ n : ℕ, (Fin n → ℕ) → Δ →
                   _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) ℂ)
                 (Fpot : ((ℕ ×ₗ Fin Ldim) →₀ ℕ) → RNov)
                 [gNov : SupercommutativeRing RNov]
                 (dual : (Fin Ldim → ℂ) ≃ₗ[ℂ] (Fin Ldim → ℂ))
                 (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
                 (cor : Δ → ℕ → List H → Module.Dual ℂ H),
               let oddZ (a : Fin Ldim) := decide (degreeZ a % 2 = 1)
               let J := ℕ ×ₗ Fin Ldim
               (∀ n p d (x : Fin n → Hq), G n p d (change ∘ x) =
                 ((descendantCorrelators Zc n p).2 d x : ℚ)) →
               (∀ m d, (Fpot m).val.coeff d = descendantBulkCoefficient (fun j : J => oddZ j.2) m
                 (fun xs => if d = 0 ∧ xs.length < 3 then 0 else
                   (-1 : ℂ) ^ (xs.map Prod.fst).sum *
                     G xs.length (fun i => (xs.get i).1) d
                       (fun i => basisZ (xs.get i).2))) →
               (∀ (w : ℤ × ZMod 2) (x : RNov), x ∈ gNov.grading w ↔
                 ∀ d, x.val.coeff d ≠ 0 → (grade d, (0 : ZMod 2)) = w) →
               OrdinaryFundamentalSolutionInputs Zc B cor →
               (∀ a b, (∑ c, B (basisZ b) (basisZ c) * dual (Pi.single a 1) c) =
                 if b = a then 1 else 0) →
               (∀ (d : Δ) (m : Fin Ldim →₀ ℕ) (a b : Fin Ldim) (k : ℕ),
                 let L2 := Fin (k + 1) ×ₗ Fin Ldim
                 let primary (i : Fin Ldim) : L2 := (0, i)
                 let parity (j : L2) : ZMod 2 := degreeZ j.2
                 let includeJet (j : L2) : J := (j.1.val, j.2)
                 let jet (v : {v : L2 →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
                   (Fpot (Finsupp.mapDomain includeJet v.val)).val.coeff d
                 let index := Finsupp.mapDomain primary m
                 B (genusZeroFundamentalSolution B basisZ oddZ cor (basisZ a) (oddZ a) d m (k + 1))
                     (basisZ b) =
                   if h : ∀ j, parity j = 1 → index j ≤ 1 then
                     (-1 : ℂ) ^ k * coordinateShift parity (primary a)
                       (coordinateShift parity (Fin.last k, b) jet) ⟨index, h⟩ else 0) →
               OrdinaryRulingOnFormalGerm oneIndex degreeZ (TopologicalSpace.dim Zc.over.left) dual Fpot →
               ∀ j : Fin (r - 1),
               let degA : ℤ := -2
               let hdegA : degA < 0 := by decide
               ∃ (laur : LaurentGradedCompletionData ℂ 2 degA)
                   (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
                     laur.2.2.2.1 QW inferInstance degC wt dseq),
               letI : CommRing laur.1 := laur.2.1
               letI : Algebra ℂ laur.1 := laur.2.2.1
               let Eb : Type := {a : {n : ℕ // 0 < n} // Even (dseq a)}
               let Ob : Type := {a : {n : ℕ // 0 < n} // Odd (dseq a)}
               letI : Ring (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ))) :=
                 Algebra.TensorProduct.instRing
               letI : Algebra ℂ (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ))) :=
                 Algebra.TensorProduct.instAlgebra
               letI : Ring (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW)) :=
                 Algebra.TensorProduct.instRing
               letI : Algebra ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW)) :=
                 Algebra.TensorProduct.instAlgebra
               letI : Ring (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW))
                   (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ)))) :=
                 Algebra.TensorProduct.instRing
               letI : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW))
                   (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ)))) :=
                 Algebra.TensorProduct.instAlgebra
               let bulkBasis := (MvPolynomial.basisMonomials Eb ℂ).tensorProduct (@Finsupp.basisSingleOne ℂ Ob _).ExteriorAlgebra
               let ξ (idx : Fin N ×ₗ ℕ) :=
                 if h : Even (dseq (jframe idx)) then
                   bulkBasis (Finsupp.single ⟨jframe idx, h⟩ 1, ∅)
                 else bulkBasis (0, {⟨jframe idx, Nat.not_even_iff_odd.mp h⟩})
               let bulkMon (m : (Fin N ×ₗ ℕ) →₀ ℕ) :=
                 ((m.support.sort (· ≤ ·)).map fun idx => ξ idx ^ (m idx)).prod
               let Idx : Type := ℤ × ℤ × ↥QW × ((Fin N ×ₗ ℕ) →₀ ℕ)
               let monomial (idx : Idx) :=
                 (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C (Polynomial.X ^ (idx.1.toNat)) *
                     LaurentPolynomial.T idx.2.1) ⊗ₜ[ℂ]
                   AddMonoidAlgebra.single idx.2.2.1 (1 : ℂ)) ⊗ₜ[ℂ] bulkMon idx.2.2.2
               let PP (w : ℤ) (p : ZMod 2) : Submodule ℂ
                   (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW))
                     (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ)))) :=
                 Submodule.span ℂ {x | ∃ (a b c : ℤ), a + b + c = w ∧
                   ∃ s ∈ laur.2.2.2.1 a, ∃ m ∈ AddMonoidAlgebra.gradeBy ℂ degC b,
                     ∃ b3 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dseq (c, p),
                       x = (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b3}
               let q := tgt.quotData
               let toComp (x : ↥tgt.algebra) : degreewiseBulkCoordinateCompletion q :=
                 tgt.algebra_eq ▸ x
               let project (w : ℤ) (Nn : ℕ) (x : degreewiseBulkCoordinateCompletion q) :=
                 (q.quotientTower w).limπ Nn (degreewiseCompletionComponent q x w)
               let σc (a : Fin Ldim) (idx : Idx) : ℂ :=
                 if idx.1 = 0 then basisZ.repr ((primary j) (idx.2.2.1.val, idx.2.1) idx.2.2.2) a else 0
               let uc (n : ℕ) (a : Fin Ldim) (idx : Idx) : ℂ :=
                 if idx.1 = (n : ℤ) then
                   basisZ.repr (((regular j) (idx.2.2.1.val, idx.2.1) idx.2.2.2).coeff n) a
                 else 0
               let ptc (zn : ℤ) (a : Fin Ldim) (idx : Idx) : ℂ :=
                 if idx.1 = zn then basisZ.repr (cz j (idx.2.2.1.val, idx.2.1) idx.2.2.2 (zn - 1)) a else 0
               ∃ (R' : Type) (iR : Ring R'), letI := iR; ∃ (iA : Algebra ℂ R'), letI := iA; ∃ (iS : SupercommutativeRing R'), letI := iS; ∃ (iU : UniformSpace R'), letI := iU; ∃ (iUA : IsUniformAddGroup R'), letI := iUA; ∃ (iTR : IsTopologicalRing R'), letI := iTR; ∃ (iT2 : T2Space R'), letI := iT2; ∃ (ext : ↥(novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ) →A[ℂ] R') (φ : R' →ₐ[ℂ] ↥tgt.algebra) (τ' : Fin Ldim → R') (v' : ℕ → Fin Ldim → R') (pt : ℤ → Fin Ldim → R') (Filt : ℕ → Ideal R'),
                 let τloop (n : ℤ) (a : Fin Ldim) : R' := if n = 0 then τ' a else 0
                 let vloop (n : ℤ) (a : Fin Ldim) : R' := if 0 ≤ n then v' n.toNat a else 0
                 let Fp (m : (ℕ ×ₗ Fin Ldim) →₀ ℕ) : R' := ext (Fpot m)
                 let dualMat (a b : Fin Ldim) : ℂ := dual (Pi.single a 1) b
                 let t' (k : ℕ) (a : Fin Ldim) : R' :=
                   pt (k : ℤ) a - (if k = 1 ∧ a = oneIndex then 1 else 0)
                 letI : GradedRing (SupercommutativeRing.grading (A := R')) :=
                   SupercommutativeRing.graded
                 (∀ U ∈ nhds (0 : R'), ∃ I : Ideal R', I.IsTwoSided ∧
                   I.IsHomogeneous (SupercommutativeRing.grading (A := R')) ∧
                   IsOpen (I : Set R') ∧ (I : Set R') ⊆ U) ∧
                 (∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R')) ∧
                 (∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U) ∧
                 Continuous ext ∧
                 (∀ (w : ℤ × ZMod 2) (r : RNov), r ∈ gNov.grading w →
                   ext r ∈ SupercommutativeRing.grading (A := R') w) ∧
                 (∀ (w : ℤ) (r : RNov),
                   (∀ d, r.val.coeff d ≠ 0 →
                     novikov_ring.actualNovikovGrading Zc.over (TopologicalSpace.dim Zc.over.left) d = w) →
                   ext r ∈ SupercommutativeRing.grading (A := R') (w, 0)) ∧
                 Function.Injective φ ∧
                 (∀ (w : ℤ) (Nn : ℕ), @Continuous R' _ _ ⊥
                   (fun x : R' => project w Nn (toComp (φ x)))) ∧
                 (∀ (w : ℤ) (x : R'), x ∈ SupercommutativeRing.grading (A := R') (w, 0) →
                   ∀ v, v ≠ w → degreewiseCompletionComponent q (toComp (φ x)) v = 0) ∧
                 (∀ (w : ℤ) (x : R'), x ∈ SupercommutativeRing.grading (A := R') (w, 1) →
                   (∀ v, v ≠ w → degreewiseCompletionComponent q (toComp (φ x)) v = 0) ∧
                   φ x * φ x = 0) ∧
                 (∀ (w : ℤ) (p : ZMod 2) (x : R'),
                   x ∈ SupercommutativeRing.grading (A := R') (w, p) →
                   ∀ Nn, ∃ y : TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW))
                       (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ))),
                     y ∈ PP w p ∧ project w Nn (toComp (φ x)) =
                       project w Nn (degreewiseCompletionCanonicalMap q y)) ∧
                 (∀ (x : RNov) (w : ℤ) (Nn : ℕ), ∃ s : Finset Δ, ∀ t, s ⊆ t →
                   ∀ (qq : Δ → ↥QW),
                     (∀ c, (qq c).val =
                       ((masterFourierNovikovExponents X I r hr codimension g).2.2 c).1) →
                   project w Nn (toComp (φ (ext x))) = project w Nn
                     (degreewiseCompletionCanonicalMap q
                       (∑ c' ∈ t, (Complex.exp (hScalar r j.val *
                           (((masterFourierNovikovExponents X I r hr codimension g).2.2 c').2 : ℂ)) *
                         (x.val.coeff c')) • monomial (0,
                         ((masterFourierNovikovExponents X I r hr codimension g).2.2 c').2,
                         qq c', 0)))) ∧
                 (∀ a w Nn, ∃ s : Finset Idx, ∀ t, s ⊆ t →
                   project w Nn (toComp (φ (τ' a))) = project w Nn
                     (degreewiseCompletionCanonicalMap q
                       (∑ idx ∈ t, σc a idx • monomial idx))) ∧
                 (∀ n a w Nn, ∃ s : Finset Idx, ∀ t, s ⊆ t →
                   project w Nn (toComp (φ (v' n a))) = project w Nn
                     (degreewiseCompletionCanonicalMap q
                       (∑ idx ∈ t, uc n a idx • monomial (0, idx.2)))) ∧
                 (∀ (zn : ℤ), 0 ≤ zn → ∀ a w Nn, ∃ s : Finset Idx, ∀ t, s ⊆ t →
                   project w Nn (toComp (φ (pt zn a))) = project w Nn
                     (degreewiseCompletionCanonicalMap q
                       (∑ idx ∈ t, ptc zn a idx • monomial (0, idx.2)))) ∧
                 (∀ a, IsTopologicallyNilpotent (τ' a)) ∧
                 (∀ n a, IsTopologicallyNilpotent
                   (v' n a - (if n = 0 ∧ a = oneIndex then 1 else 0))) ∧
                 (∀ a, τ' a ∈ SupercommutativeRing.grading (A := R')
                   (2 - (degreeZ a : ℤ), -(degreeZ a : ZMod 2))) ∧
                 (∀ (n : ℕ) a, v' n a ∈ SupercommutativeRing.grading (A := R')
                   (-(degreeZ a : ℤ) - 2 * (n : ℤ), -(degreeZ a : ZMod 2))) ∧
                 (∀ n a, pt n a ∈ SupercommutativeRing.grading (A := R')
                   (2 - (degreeZ a : ℤ) - 2 * n, -(degreeZ a : ZMod 2))) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin Ldim | τloop j.1 j.2 ∉ U}.Finite) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin Ldim | vloop j.1 j.2 ∉ U}.Finite) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin Ldim | pt j.1 j.2 ∉ U}.Finite) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, τloop n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degreeZ a : ℤ) - 2 * n, w.2 - (degreeZ a : ZMod 2))) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, vloop n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degreeZ a : ℤ) - 2 * n, w.2 - (degreeZ a : ZMod 2))) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, pt n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degreeZ a : ℤ) - 2 * n, w.2 - (degreeZ a : ZMod 2))) ∧
                 OrdinaryRulingAtCoefficients oneIndex degreeZ
                   (TopologicalSpace.dim Zc.over.left) dual Fp ∧
                 pt ∈ formalGermGraph degreeZ oneIndex dualMat Fp ∧
                 (∀ (hc : ∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R'))
                   (hf : ∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U)
                   (heC : Continuous ext)
                   (hed : ∀ (w : ℤ) (r : ↥(novikovRing ℂ Zc.over (TopologicalSpace.dim Zc.over.left) AZ hAZ)),
                     (∀ (d : effectiveNumericalCurveClasses Zc.over.hom),
                       r.val.coeff d ≠ 0 →
                       novikov_ring.actualNovikovGrading Zc.over (TopologicalSpace.dim Zc.over.left) d = w) →
                     ext r ∈ SupercommutativeRing.grading (A := R') (w, 0)),
                   pt ∈ @Prod.snd _ _ (actualGenusZeroGiventalCone Zc AZ hAZ basisZ degreeZ clsZ
                     hclsZ oneIndex hdegOne _hone) R' ‹Ring R'› ‹Algebra ℂ R'›
                     ‹SupercommutativeRing R'› ‹UniformSpace R'› ‹IsUniformAddGroup R'›
                     ‹IsTopologicalRing R'› ‹T2Space R'› Filt ⟨hc, hf⟩ ext heC hed) ∧
                 t' ∈ germDisplacements (fun i => (degreeZ i : ℤ)) ∧
                 (fun k a => if k = 0 then τ' a else 0) ∈ germDisplacements
                   (fun i => (degreeZ i : ℤ)) ∧
                 laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA ∧
                 tgt = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
                   laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
                   QW inferInstance degC wt hwt dseq


end HodgeAtoms
