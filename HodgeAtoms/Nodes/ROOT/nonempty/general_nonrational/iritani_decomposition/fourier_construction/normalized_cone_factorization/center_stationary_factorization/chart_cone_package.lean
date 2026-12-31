module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Topology.Algebra.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_homogeneous_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import Mathlib.Topology.Algebra.InfiniteSum.Group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_center_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_cone_clauses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring.api

public noncomputable section
open Filter TauCeti CategoryTheory
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped TensorProduct DirectSum Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))


variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ} {wt : ↥QW →+ ℝ}
    {d : Pos → ℕ} {N : ℕ}

/-- The sorted bulk monomial of an enumeration, with the generator chosen inside or outside the
basis. -/
theorem chart_bulk_generator (e : Lex (Fin N × ℕ) → Pos) (j : Lex (Fin N × ℕ)) :
    (if h : Even (d (e j)) then BBase[d] (Finsupp.single ⟨e j, h⟩ 1, ∅)
      else BBase[d] (0, {⟨e j, Nat.not_even_iff_odd.mp h⟩})) = BBase[d] gen[d,e,j] := by
  split_ifs <;> rfl

open scoped Classical in
/-- The stationary chart ring of the center with its embedding in the completion, in the form used
for the normalized cone membership. The families `τ`, `v` and the values `cz` of the fundamental
solution are read in the chart ring, and `Cone` is any property which holds for every point of the
formal graph of the transported potential. -/
theorem exists_chart_cone_package [Finset.HasAntidiagonal ↥QW] (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q) (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    (hdegC : ∀ q, Even (degC q))
    (jframe : Lex (Fin N × ℕ) → Pos) (hj : Function.Bijective jframe)
    (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, θ j = 2 - (d (jframe j) : ℤ))
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (A : AddSubmonoid ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)))
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hA : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    {D : Type} [AddCommMonoid D] {E : D →+ ℝ}
    (S : Subalgebra ℂ (NovikovSeries ℂ D E)) (deg : D → ℤ)
    (hs : ∀ x : S, (deg '' Function.support x.val.coeff).Finite)
    (exps : D → Λ × ℤ) (q : D →+ ↥QW) (k : D →+ ℤ) (hq : ∀ a, (q a).val = (exps a).1)
    (hk : ∀ a, k a = (exps a).2) (h : ℂ)
    (hdeg : ∀ a, degC (q a) - 2 * k a = deg a)
    (hpole : ∀ a, -(bound (exps a).1 0 : ℤ) ≤ (exps a).2)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite)
    [gS : SupercommutativeRing S] [IsUniformAddGroup S] [IsTopologicalRing S] [T2Space S]
    (hgS : ∀ (w : ℤ × ZMod 2) (x : S), x ∈ gS.grading w ↔
      ∀ a, x.val.coeff a ≠ 0 → (deg a, (0 : ZMod 2)) = w)
    {L : ℕ} (u : Fin L) (degree : Fin L → ℕ) (dim : ℕ) (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → S)
    (hrul : OrdinaryRulingOnFormalGerm u degree dim dual F)
    {H : Type} [Ring H] [Module ℂ H]
    (b : Module.Basis (Fin L) ℂ H) (hbu : b u = 1) (hdu : degree u = 0)
    (Sol : Fin L → D × (Fin L →₀ ℕ) → ℕ → H)
    (hS0 : ∀ t a P c, b.repr (Sol t (a, P) 0) c = if a = 0 ∧ P = 0 ∧ t = c then 1 else 0)
    (hS : ∀ t a P n c, b.repr (Sol t (a, P) (n + 1)) c =
      ∑ c', dual (Pi.single c' 1) c * (-1 : ℂ) ^ (n + degree c') *
        coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
          (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
            (toLex (n, c')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0, i)))
    (τ : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → H)
    (v : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → Polynomial H)
    (hτA : ∀ l m, (l, m) ∉ A → τ l m = 0) (hvA : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ0 : τ 0 0 = 0) (hv0 : v 0 0 = 1)
    (hτdeg : ∀ (l : ↥QW) (n : ℤ) m c, b.repr (τ (l.val, n) m) c ≠ 0 →
      degC l - 2 * n + (m.sum fun j n => (n : ℤ) * θ j) = 2 - (degree c : ℤ))
    (hvdeg : ∀ (l : ↥QW) (n : ℤ) m (i : ℕ) c, b.repr ((v (l.val, n) m).coeff i) c ≠ 0 →
      degC l - 2 * n + (m.sum fun j n => (n : ℤ) * θ j) = -(degree c : ℤ) - 2 * (i : ℤ))
    (cz : Λ × ℤ → (Lex (Fin N × ℕ) →₀ ℕ) → ℤ → H)
    (hcz : ∀ l m z, cz l m z = familyValue (familyTwist θ A hA)
      (novikovSeries θ A hA exps fun a => Complex.exp (h * ((exps a).2 : ℂ)))
      Sol b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z)
    (Cone : ∀ (R' : Type) [Ring R'] [Algebra ℂ R'] [SupercommutativeRing R'] [UniformSpace R']
      [IsUniformAddGroup R'] [IsTopologicalRing R'] [T2Space R'],
      (ℕ → Ideal R') → (S →A[ℂ] R') → (ℤ → Fin L → R') → Prop)
    (hCone : ∀ (R' : Type) [Ring R'] [Algebra ℂ R'] [SupercommutativeRing R'] [UniformSpace R']
      [IsUniformAddGroup R'] [IsTopologicalRing R'] [T2Space R'] (I : ℕ → Ideal R')
      (ext : S →A[ℂ] R') (pt : ℤ → Fin L → R'),
      pt ∈ formalGermGraph degree u (fun a b => dual (Pi.single a 1) b) (fun m => ext (F m)) →
        Cone R' I ext pt) :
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
               ∃ (R' : Type) (iR : Ring R'), letI := iR; ∃ (iA : Algebra ℂ R'), letI := iA; ∃ (iS : SupercommutativeRing R'), letI := iS; ∃ (iU : UniformSpace R'), letI := iU; ∃ (iUA : IsUniformAddGroup R'), letI := iUA; ∃ (iTR : IsTopologicalRing R'), letI := iTR; ∃ (iT2 : T2Space R'), letI := iT2; ∃ (ext : S →A[ℂ] R') (φ : R' →ₐ[ℂ] ↥tgt.algebra) (τ' : Fin L → R') (v' : ℕ → Fin L → R') (pt : ℤ → Fin L → R') (Filt : ℕ → Ideal R'),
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
                 (∀ (w : ℤ × ZMod 2) (r : S), r ∈ gS.grading w →
                   ext r ∈ SupercommutativeRing.grading (A := R') w) ∧
                 (∀ (w : ℤ) (r : S),
                   (∀ a, r.val.coeff a ≠ 0 → deg a = w) →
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
                 (∀ (x : S) (w : ℤ) (Nn : ℕ), ∃ s : Finset D, ∀ t, s ⊆ t →
                   ∀ (qq : D → ↥QW),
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
                   dim dual Fp ∧
                 pt ∈ formalGermGraph degree u dualMat Fp ∧
                 Cone R' Filt ext pt ∧
                 (fun (k : ℕ) (a : Fin L) => pt (k : ℤ) a - (if k = 1 ∧ a = u then (1 : R') else 0)) ∈
                   germDisplacements (A := R') (fun i => (degree i : ℤ)) ∧
                 (fun (k : ℕ) (a : Fin L) => if k = 0 then τ' a else (0 : R')) ∈
                   germDisplacements (A := R') (fun i : Fin L => (degree i : ℤ)) ∧
                 laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA ∧
                 tgt = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
                   laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
                   QW inferInstance degC wt hwt d := by
  let e : Lex (Fin N × ℕ) ≃ Pos := Equiv.ofBijective jframe hj
  have hex : (fun a => ((q a).val, k a)) = exps := funext fun a => Prod.ext (hq a) (hk a)
  obtain ⟨U, hUA, hUR, hT2, ext, τ', v', pt, Filt, ⟨hnb, hcomp, hcof, hcont⟩,
    ⟨hextG, hext0, hextS⟩, ⟨hτs, hvs, hps⟩, ⟨hτn, hvn, hτG, hvG, hpG⟩, ⟨hvl, hpl⟩, hrul', hgraph,
    hdis⟩ := exists_chart_center_point (chartTgt QW degC wt hwt d) e bound hb0 hsup hwtpos hwtfin
      hdegC θ hθ A hAmem hA S deg hs q k h hdeg (fun a => by rw [hq, hk]; exact hpole a) hfib hgS
      u degree dim dual F hrul b hbu hdu Sol hS0 hS (fun s => τ s.1 s.2) (fun s => v s.1 s.2)
      (fun s hs => hτA _ _ hs) (fun s hs => hvA _ _ hs) hτ0 hv0
      (fun a c ha => hτdeg a.2.1 a.1 a.2.2 c ha) (fun a n c ha => hvdeg a.2.1 a.1 a.2.2 n c ha)
      (fun s => cz s.1 s.2) (fun s z => by rw [hcz, ← hex])
  have hbulk : ∀ m : Lex (Fin N × ℕ) →₀ ℕ,
      ((m.support.sort (· ≤ ·)).map fun j =>
        (if h : Even (d (jframe j)) then BBase[d] (Finsupp.single ⟨jframe j, h⟩ 1, ∅)
          else BBase[d] (0, {⟨jframe j, Nat.not_even_iff_odd.mp h⟩})) ^ (m j)).prod =
        ((m.support.sort (· ≤ ·)).map fun j => BBase[d] gen[d,jframe,j] ^ (m j)).prod := by
    intro m
    simp only [chart_bulk_generator]
  have hzero : ∀ U ∈ 𝓝 (0 : ↥(chartSubalgebra (chartTgt QW degC wt hwt d) e bound hb0 hsup)),
      {j : ℤ × Fin L | (if j.1 = 0 then τ' j.2 else 0) ∉ U}.Finite := by
    intro U hU
    refine (Set.finite_range fun i : Fin L => ((0 : ℤ), i)).subset ?_
    rintro ⟨n, i⟩ hi
    by_cases hn : n = 0
    · exact ⟨i, by rw [hn]⟩
    · have h1 : (if n = 0 then τ' i else 0) ∉ U := hi
      rw [ite_eq_right hn] at h1
      exact absurd (mem_of_mem_nhds hU) h1
  have hidx : ∀ (z0 : ℤ) (c : ℤ × ↥QW × (Lex (Fin N × ℕ) →₀ ℕ) → ℂ)
      (f : ℤ × ↥QW × (Lex (Fin N × ℕ) →₀ ℕ) →
        ↥(chartSubalgebra (chartTgt QW degC wt hwt d) e bound hb0 hsup))
      (x : ↥(chartSubalgebra (chartTgt QW degC wt hwt d) e bound hb0 hsup)),
      (∀ a, chartAlgEquiv (chartTgt QW degC wt hwt d) (f a : ↥(chartTgt QW degC wt hwt d).algebra) =
        c a • degreewiseCompletionCanonicalMap (chartTgt QW degC wt hwt d).quotData
          ((chartLaurT a.1 ⊗ₜ[ℂ] AddMonoidAlgebra.single a.2.1 (1 : ℂ)) ⊗ₜ[ℂ]
            ((a.2.2.support.sort (· ≤ ·)).map fun j => BBase[d] gen[d,jframe,j] ^ (a.2.2 j)).prod)) →
      HasSum f x →
      ∀ y : ℤ × ℤ × ↥QW × (Lex (Fin N × ℕ) →₀ ℕ) →
        (chartLaur.1 ⊗[ℂ] AddMonoidAlgebra ℂ ↥QW) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d,
      (∀ i, i.1 ≠ z0 → y i = 0) →
      (∀ a, y (z0, a) = c a • ((chartLaur.presentation.polynomialMap
          (LaurentPolynomial.C (Polynomial.X ^ ((0 : ℤ).toNat)) * LaurentPolynomial.T a.1) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a.2.1 (1 : ℂ)) ⊗ₜ[ℂ]
            ((a.2.2.support.sort (· ≤ ·)).map fun j =>
              (if h : Even (d (jframe j)) then BBase[d] (Finsupp.single ⟨jframe j, h⟩ 1, ∅)
              else BBase[d] (0, {⟨jframe j, Nat.not_even_iff_odd.mp h⟩})) ^ (a.2.2 j)).prod)) →
      ∀ (w : ℤ) (n : ℕ), ∃ s : Finset (ℤ × ℤ × ↥QW × (Lex (Fin N × ℕ) →₀ ℕ)), ∀ t, s ⊆ t →
        ((chartTgt QW degC wt hwt d).quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent (chartTgt QW degC wt hwt d).quotData
            ((chartTgt QW degC wt hwt d).algebra_eq ▸ (x : ↥(chartTgt QW degC wt hwt d).algebra)) w) =
        ((chartTgt QW degC wt hwt d).quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent (chartTgt QW degC wt hwt d).quotData
            (degreewiseCompletionCanonicalMap (chartTgt QW degC wt hwt d).quotData
              (∑ i ∈ t, y i)) w) := by
    intro z0 c f x hf hx y hy0 hy w n
    have h1 := chart_level_sum (chartTgt QW degC wt hwt d) e bound hb0 hsup (fun a => (z0, a))
      (fun a a' haa => (Prod.mk.inj haa).2) f x hx y (fun a => by
        rw [hy a, chartLaurT_of_zero, hbulk, map_smul]
        exact hf a)
      (fun i hi => hy0 i fun h0 => hi ⟨i.2, Prod.ext h0.symm rfl⟩) w n (hcont w n)
    simp only [chartAlgEquiv_apply] at h1
    exact h1
  intro degA hdegA
  refine ⟨chartLaur, chartTgt QW degC wt hwt d,
    ↥(chartSubalgebra (chartTgt QW degC wt hwt d) e bound hb0 hsup), inferInstance, inferInstance,
    chartSubalgebraSupercommutativeRing (chartTgt QW degC wt hwt d) e bound hb0 hsup, U, hUA, hUR,
    hT2, ext, (chartSubalgebra (chartTgt QW degC wt hwt d) e bound hb0 hsup).val, τ', v', pt, Filt,
    hnb, hcomp, hcof, ext.continuous, hextG, hext0, Subtype.val_injective, ?c1, ?c2, ?c3, ?c4, ?c5,
    ?c6, ?c7, ?c8, hτn, hvn, hτG, hvG, hpG, hzero, hvl, hpl, ?c9, ?c10, ?c11, hrul', hgraph,
    hCone _ Filt ext pt hgraph, hdis, mem_germDisplacements_of_zeroth degree τ' hτn hτG, rfl, rfl⟩
  case c1 =>
    intro w n
    have h1 := hcont w n
    simp only [chartAlgEquiv_apply] at h1
    exact h1
  case c2 =>
    intro w x hx u' hu'
    have h1 := chart_component_eq_zero (chartTgt QW degC wt hwt d) e bound hb0 hsup w 0 x hx u' hu'
    rw [chartAlgEquiv_apply] at h1
    exact h1
  case c3 =>
    intro w x hx
    refine ⟨fun u' hu' => ?_, chart_odd_square_zero (chartTgt QW degC wt hwt d) e bound hb0 hsup w x
      hx⟩
    have h1 := chart_component_eq_zero (chartTgt QW degC wt hwt d) e bound hb0 hsup w 1 x hx u' hu'
    rw [chartAlgEquiv_apply] at h1
    exact h1
  case c4 =>
    intro w p x hx n
    have h1 := chart_representative (chartTgt QW degC wt hwt d) e bound hb0 hsup w p x hx n
    simp only [chartAlgEquiv_apply] at h1
    exact h1
  case c5 =>
    intro x w n
    obtain ⟨f, hf, hx⟩ := hextS x
    have h1 := chart_level_sum (chartTgt QW degC wt hwt d) e bound hb0 hsup id
      Function.injective_id f (ext x) hx (fun a => (Complex.exp (h * (k a : ℂ)) * x.val.coeff a) •
        ((chartLaurT (k a) ⊗ₜ[ℂ] AddMonoidAlgebra.single (q a) (1 : ℂ)) ⊗ₜ[ℂ]
          (((0 : Lex (Fin N × ℕ) →₀ ℕ).support.sort (· ≤ ·)).map fun j =>
            BBase[d] gen[d,jframe,j] ^ ((0 : Lex (Fin N × ℕ) →₀ ℕ) j)).prod))
      (fun a => (hf a).trans (map_smul _ _ _).symm)
      (fun i hi => absurd ⟨i, rfl⟩ hi) w n (hcont w n)
    obtain ⟨s, hs⟩ := h1
    refine ⟨s, fun t ht qq hqq => ?_⟩
    have h2 := hs t ht
    have h3 : ∀ a, qq a = q a := fun a => Subtype.ext ((hqq a).trans (hq a).symm)
    simp only [chartAlgEquiv_apply, ← hbulk, ← chartLaurT_of_zero, hk] at h2
    simp only [h3]
    exact h2
  case c6 =>
    intro a w n
    obtain ⟨f, hf, hx⟩ := hτs a
    refine hidx 0 _ f _ hf hx _ (fun i hi => ?_) (fun a => ?_) w n
    · simp only [ite_eq_right hi, zero_smul]
    · simp only [ite_eq_left]
  case c7 =>
    intro i a w n
    obtain ⟨f, hf, hx⟩ := hvs i a
    refine hidx (i : ℤ) _ f _ hf hx _ (fun i hi => ?_) (fun a => ?_) w n
    · simp only [ite_eq_right hi, zero_smul]
    · simp only [ite_eq_left]
  case c8 =>
    intro zn _ a w n
    obtain ⟨f, hf, hx⟩ := hps zn a
    refine hidx zn _ f _ hf hx _ (fun i hi => ?_) (fun a => ?_) w n
    · simp only [ite_eq_right hi, zero_smul]
    · simp only [ite_eq_left]
  case c9 =>
    refine ⟨{(2, 0)}, fun n a => ?_⟩
    refine AddSubgroup.mem_iSup_of_mem (2, 0) (AddSubgroup.mem_iSup_of_mem (Finset.mem_singleton_self _) ?_)
    by_cases hn : n = 0
    · simp only [ite_eq_left hn, hn, mul_zero, sub_zero, zero_sub]
      exact hτG a
    · simp only [ite_eq_right hn]
      exact zero_mem _
  case c10 =>
    refine ⟨{(0, 0)}, fun n a => ?_⟩
    refine AddSubgroup.mem_iSup_of_mem (0, 0) (AddSubgroup.mem_iSup_of_mem (Finset.mem_singleton_self _) ?_)
    by_cases hn : 0 ≤ n
    · have h1 := hvG n.toNat a
      rw [Int.toNat_of_nonneg hn] at h1
      simp only [ite_eq_left hn, zero_sub]
      exact h1
    · simp only [ite_eq_right hn]
      exact zero_mem _
  case c11 =>
    refine ⟨{(2, 0)}, fun n a => ?_⟩
    refine AddSubgroup.mem_iSup_of_mem (2, 0) (AddSubgroup.mem_iSup_of_mem (Finset.mem_singleton_self _) ?_)
    simp only [zero_sub]
    exact hpG n a


end HodgeAtoms
