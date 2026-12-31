module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_cone_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.hessian_solution_coefficient
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false


open scoped Classical in
/-- The normalized cone membership of a smooth projective variety. Let the effective curve classes
map to a finitely enumerated cone and to powers of the Laurent variable, and let `τ`, `v` have
support above a superadditive pole bound, initial values `0` and `1`, and the degrees of a primary
and of a unit family. Then the values `cz` of the fundamental solution at `(τ, v)`, with the curve
classes twisted by the exponential character, are the coefficients of a point of the ordinary
genus-zero cone over a complete graded subring of the bulk completion. -/
theorem exists_ordinary_cone_package (Y : SmoothProjectiveComplexVariety)
    [iZ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (AZ : InvertibleSheaf Y.scheme) (hAZ : IsAmple Y.scheme AZ)
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ} {wt : ↥QW →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} {N : ℕ} [Finset.HasAntidiagonal ↥QW] (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q) (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    (hdegC : ∀ q, Even (degC q))
    (jframe : Lex (Fin N × ℕ) → {a : ℕ // 0 < a}) (hj : Function.Bijective jframe)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, θ j = 2 - (d (jframe j) : ℤ))
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (exps : (effectiveNumericalCurveClasses Y.structureMap) → Λ × ℤ) (q : (effectiveNumericalCurveClasses Y.structureMap) →+ ↥QW) (k : (effectiveNumericalCurveClasses Y.structureMap) →+ ℤ) (hq : ∀ a, (q a).val = (exps a).1)
    (hk : ∀ a, k a = (exps a).2) (h : ℂ)
    (hdeg : ∀ a, degC (q a) - 2 * k a = novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a)
    (hpole : ∀ a, -(bound (exps a).1 0 : ℤ) ≤ (exps a).2)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite)
    [gS : SupercommutativeRing ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)] [IsUniformAddGroup ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)] [IsTopologicalRing ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)]
    (hgS : ∀ (w : ℤ × ZMod 2) (x : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)), x ∈ gS.grading w ↔
      ∀ a, x.val.coeff a ≠ 0 → (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a, (0 : ZMod 2)) = w)
    {L : ℕ} [NeZero L] (b : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
    (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, b i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (u : Fin L) (hdu : degree u = 0) (hbu : b u = (1 : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (G : ∀ n : ℕ, (Fin n → ℕ) → effectiveNumericalCurveClasses Y.structureMap →
      _root_.MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) →
      ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ))
    (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hG : ∀ n p d (x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
      G n p d (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n p).2 d x : ℚ))
    (hF : ∀ m d, (F m).val.coeff d =
      descendantBulkCoefficient (fun j : ℕ ×ₗ Fin L => decide (degree j.2 % 2 = 1)) m
        (fun xs => if d = 0 ∧ xs.length < 3 then 0 else
          (-1 : ℂ) ^ (xs.map Prod.fst).sum *
            G xs.length (fun i => (xs.get i).1) d (fun i => b (xs.get i).2)))
    (hin : OrdinaryFundamentalSolutionInputs Y B cor)
    (hdual : ∀ a a', (∑ c, B (b a') (b c) * dual (Pi.single a 1) c) = if a' = a then 1 else 0)
    (hess : ∀ (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : Fin L →₀ ℕ) (a c : Fin L) (k : ℕ),
      let L2 := Fin (k + 1) ×ₗ Fin L
      let primary (i : Fin L) : L2 := (0, i)
      let parity (j : L2) : ZMod 2 := degree j.2
      let includeJet (j : L2) : ℕ ×ₗ Fin L := (j.1.val, j.2)
      let jet (v : {v : L2 →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
        (F (Finsupp.mapDomain includeJet v.val)).val.coeff d
      let index := Finsupp.mapDomain primary m
      B (genusZeroFundamentalSolution B b (fun a => decide (degree a % 2 = 1)) cor (b a)
          (decide (degree a % 2 = 1)) d m (k + 1)) (b c) =
        if h : ∀ j, parity j = 1 → index j ≤ 1 then
          (-1 : ℂ) ^ k * coordinateShift parity (primary a)
            (coordinateShift parity (Fin.last k, c) jet) ⟨index, h⟩ else 0)
    (hrul : OrdinaryRulingOnFormalGerm u degree (TopologicalSpace.dim Y.over.left) dual F)
    (τ : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (v : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hsupp : ∀ l m, ¬ (l.1 ∈ QW ∧ -(bound l.1 m : ℤ) ≤ l.2) → τ l m = 0 ∧ v l m = 0)
    (hz : τ 0 0 = 0 ∧ v 0 0 = 1)
    (hτdeg : ∀ (l : ↥QW) (n : ℤ) m c, b.repr (τ (l.val, n) m) c ≠ 0 →
      degC l - 2 * n + (m.sum fun j n => (n : ℤ) * θ j) = 2 - (degree c : ℤ))
    (hvdeg : ∀ (l : ↥QW) (n : ℤ) m (i : ℕ) c, b.repr ((v (l.val, n) m).coeff i) c ≠ 0 →
      degC l - 2 * n + (m.sum fun j n => (n : ℤ) * θ j) = -(degree c : ℤ) - 2 * (i : ℤ))
    (cz : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → ℤ → (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hval : OrdinaryFourierSolutionValue Y θ exps
      (fun a => Complex.exp (h * ((exps a).2 : ℂ))) τ v cz) :
               let degA : ℤ := -2
               let hdegA : degA < 0 := by decide
               ∃ (laur : LaurentGradedCompletionData ℂ 2 degA)
                   (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
                     laur.2.2.2.1 QW inferInstance degC wt d),
               letI : CommRing laur.1 := laur.2.1
               letI : Algebra ℂ laur.1 := laur.2.2.1
               let Eb : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
               let Ob : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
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
                 if h : Even (d (jframe idx)) then
                   bulkBasis (Finsupp.single ⟨jframe idx, h⟩ 1, ∅)
                 else bulkBasis (0, {⟨jframe idx, Nat.not_even_iff_odd.mp h⟩})
               let bulkMon (m : Lex (Fin N × ℕ) →₀ ℕ) :=
                 ((m.support.sort (· ≤ ·)).map fun idx => ξ idx ^ (m idx)).prod
               let Idx : Type := ℤ × ℤ × ↥QW × (Lex (Fin N × ℕ) →₀ ℕ)
               let monomial (idx : Idx) :=
                 (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C (Polynomial.X ^ (idx.1.toNat)) *
                     LaurentPolynomial.T idx.2.1) ⊗ₜ[ℂ]
                   AddMonoidAlgebra.single idx.2.2.1 (1 : ℂ)) ⊗ₜ[ℂ] bulkMon idx.2.2.2
               let PP (w : ℤ) (p : ZMod 2) : Submodule ℂ
                   (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ ↥QW))
                     (TensorProduct ℂ (MvPolynomial Eb ℂ) (ExteriorAlgebra ℂ (Ob →₀ ℂ)))) :=
                 Submodule.span ℂ {x | ∃ (a b c : ℤ), a + b + c = w ∧
                   ∃ s ∈ laur.2.2.2.1 a, ∃ m ∈ AddMonoidAlgebra.gradeBy ℂ degC b,
                     ∃ b3 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (c, p),
                       x = (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b3}
               let q := tgt.quotData
               let toComp (x : ↥tgt.algebra) : degreewiseBulkCoordinateCompletion q :=
                 tgt.algebra_eq ▸ x
               let project (w : ℤ) (Nn : ℕ) (x : degreewiseBulkCoordinateCompletion q) :=
                 (q.quotientTower w).limπ Nn (degreewiseCompletionComponent q x w)
               let σc (a : Fin L) (idx : Idx) : ℂ :=
                 if idx.1 = 0 then b.repr (τ (idx.2.2.1.val, idx.2.1) idx.2.2.2) a else 0
               let uc (n : ℕ) (a : Fin L) (idx : Idx) : ℂ :=
                 if idx.1 = (n : ℤ) then
                   b.repr ((v (idx.2.2.1.val, idx.2.1) idx.2.2.2).coeff n) a
                 else 0
               let ptc (zn : ℤ) (a : Fin L) (idx : Idx) : ℂ :=
                 if idx.1 = zn then b.repr (cz (idx.2.2.1.val, idx.2.1) idx.2.2.2 (zn - 1)) a else 0
               ∃ (R' : Type) (iR : Ring R'), letI := iR; ∃ (iA : Algebra ℂ R'), letI := iA; ∃ (iS : SupercommutativeRing R'), letI := iS; ∃ (iU : UniformSpace R'), letI := iU; ∃ (iUA : IsUniformAddGroup R'), letI := iUA; ∃ (iTR : IsTopologicalRing R'), letI := iTR; ∃ (iT2 : T2Space R'), letI := iT2; ∃ (ext : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ) →A[ℂ] R') (φ : R' →ₐ[ℂ] ↥tgt.algebra) (τ' : Fin L → R') (v' : ℕ → Fin L → R') (pt : ℤ → Fin L → R') (Filt : ℕ → Ideal R'),
                 let τloop (n : ℤ) (a : Fin L) : R' := if n = 0 then τ' a else 0
                 let vloop (n : ℤ) (a : Fin L) : R' := if 0 ≤ n then v' n.toNat a else 0
                 let Fp (m : (ℕ ×ₗ Fin L) →₀ ℕ) : R' := ext (F m)
                 let dualMat (a b : Fin L) : ℂ := dual (Pi.single a 1) b
                 letI : GradedRing (SupercommutativeRing.grading (A := R')) :=
                   SupercommutativeRing.graded
                 (∀ U ∈ nhds (0 : R'), ∃ I : Ideal R', I.IsTwoSided ∧
                   I.IsHomogeneous (SupercommutativeRing.grading (A := R')) ∧
                   IsOpen (I : Set R') ∧ (I : Set R') ⊆ U) ∧
                 (∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R')) ∧
                 (∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U) ∧
                 Continuous ext ∧
                 (∀ (w : ℤ × ZMod 2) (r : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)), r ∈ gS.grading w →
                   ext r ∈ SupercommutativeRing.grading (A := R') w) ∧
                 (∀ (w : ℤ) (r : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)),
                   (∀ a, r.val.coeff a ≠ 0 → novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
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
                 (∀ (x : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)) (w : ℤ) (Nn : ℕ), ∃ s : Finset (effectiveNumericalCurveClasses Y.structureMap), ∀ t, s ⊆ t →
                   ∀ (qq : (effectiveNumericalCurveClasses Y.structureMap) → ↥QW),
                     (∀ c, (qq c).val =
                       (exps c).1) →
                   project w Nn (toComp (φ (ext x))) = project w Nn
                     (degreewiseCompletionCanonicalMap q
                       (∑ c' ∈ t, (Complex.exp (h *
                           ((exps c').2 : ℂ)) *
                         (x.val.coeff c')) • monomial (0,
                         (exps c').2,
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
                   (v' n a - (if n = 0 ∧ a = u then 1 else 0))) ∧
                 (∀ a, τ' a ∈ SupercommutativeRing.grading (A := R')
                   (2 - (degree a : ℤ), -(degree a : ZMod 2))) ∧
                 (∀ (n : ℕ) a, v' n a ∈ SupercommutativeRing.grading (A := R')
                   (-(degree a : ℤ) - 2 * (n : ℤ), -(degree a : ZMod 2))) ∧
                 (∀ n a, pt n a ∈ SupercommutativeRing.grading (A := R')
                   (2 - (degree a : ℤ) - 2 * n, -(degree a : ZMod 2))) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin L | τloop j.1 j.2 ∉ U}.Finite) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin L | vloop j.1 j.2 ∉ U}.Finite) ∧
                 (∀ U ∈ nhds (0 : R'), {j : ℤ × Fin L | pt j.1 j.2 ∉ U}.Finite) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, τloop n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, vloop n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
                 (∃ W : Finset (ℤ × ZMod 2), ∀ n a, pt n a ∈
                   ⨆ w ∈ W, SupercommutativeRing.grading (A := R')
                     (w.1 - (degree a : ℤ) - 2 * n, w.2 - (degree a : ZMod 2))) ∧
                 OrdinaryRulingAtCoefficients u degree
                   (TopologicalSpace.dim Y.over.left) dual Fp ∧
                 pt ∈ formalGermGraph degree u dualMat Fp ∧
                 (∀ (hc : ∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R'))
                   (hf : ∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U)
                   (heC : Continuous ext)
                   (hed : ∀ (w : ℤ) (r : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)), (∀ a, r.val.coeff a ≠ 0 → novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
                     ext r ∈ SupercommutativeRing.grading (A := R') (w, 0)),
                   pt ∈ (actualGenusZeroGiventalCone Y AZ hAZ b degree cls hcls u hdu hbu).2 R' Filt
                     ⟨hc, hf⟩ ext heC hed) ∧
                 (fun (k : ℕ) (a : Fin L) => pt (k : ℤ) a - (if k = 1 ∧ a = u then (1 : R') else 0)) ∈
                   germDisplacements (A := R') (fun i => (degree i : ℤ)) ∧
                 (fun (k : ℕ) (a : Fin L) => if k = 0 then τ' a else (0 : R')) ∈
                   germDisplacements (A := R') (fun i : Fin L => (degree i : ℤ)) ∧
                 laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA ∧
                 tgt = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
                   laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
                   QW inferInstance degC wt hwt d := by
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap := iZ
  let _ : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
    (Y.over.left ↘ Spec (.of ℂ)) := iZ
  obtain ⟨A, hAmem, hA⟩ := exists_poleCone QW wt hwtpos hwtfin bound hb0 hsup
  have hd := ordinaryRulingOnFormalGerm_dual u degree _ dual F hrul
  have hτA : ∀ l m, (l, m) ∉ A → τ l m = 0 := fun l m h =>
    (hsupp l m fun h' => h ((hAmem (l, m)).mpr h')).1
  have hvA : ∀ l m, (l, m) ∉ A → v l m = 0 := fun l m h =>
    (hsupp l m fun h' => h ((hAmem (l, m)).mpr h')).2
  have hS : ∀ t a P n c, b.repr (basisSolution Y B cor b degree t (a, P) (n + 1)) c =
      ∑ c', dual (Pi.single c' 1) c * (-1 : ℂ) ^ (n + degree c') *
        coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
          (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
            (toLex (n, c')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0, i)) := by
    intro t a P n c
    rw [basisSolution_def]
    exact fundamentalSolution_repr_eq_hessian b degree _ B cor dual hdual hd.1 hd.2
      (fun m d => (F m).val.coeff d) hess a P t c n
  exact exists_chart_cone_package hwt hwtpos hwtfin hdegC jframe hj θ hθ bound hb0 hsup A hAmem hA
    (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)
    (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left))
    (fun x => novikovRing_finiteGradingImage ℂ Y.over _ AZ hAZ x) exps q k hq hk h hdeg hpole
    hfib hgS u degree (TopologicalSpace.dim Y.over.left) dual F hrul b hbu hdu
    (basisSolution Y B cor b degree) (fun t a P c => (basisSolution_repr_zero Y B cor b degree t a P c).trans (by congr)) hS τ v hτA hvA hz.1
    hz.2 hτdeg hvdeg cz
    (fun l m z => OrdinaryFourierSolutionValue.eq_familyValue Y B cor hin b degree
      (fun i => ⟨cls i, hcls i⟩) θ exps _ A hA
      (fun a => (hAmem _).mpr ⟨by rw [← hq]; exact (q a).2, hpole a⟩) hτA hvA hval l m z)
    (fun R' _ _ _ _ _ _ _ Filt ext pt =>
      ∀ (hc : ∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R'))
        (hf : ∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U)
        (heC : Continuous ext)
        (hed : ∀ (w : ℤ) (r : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) AZ hAZ)), (∀ a, r.val.coeff a ≠ 0 → novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a = w) →
          ext r ∈ SupercommutativeRing.grading (A := R') (w, 0)),
        pt ∈ (actualGenusZeroGiventalCone Y AZ hAZ b degree cls hcls u hdu hbu).2 R'
          Filt ⟨hc, hf⟩ ext heC hed)
    (fun R' _ _ _ _ _ _ _ Filt ext pt hpt hc hf heC hed =>
      mem_ordinaryCone_of_formalGermGraph Y AZ hAZ b degree cls hcls G F dual B cor hG hF
        hin hdual u hdu hbu R' Filt ⟨hc, hf⟩ ext heC hed pt hpt)

end HodgeAtoms
