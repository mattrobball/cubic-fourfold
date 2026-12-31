module

public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.cone_bulk_scalar_action_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.fourier_chamber_scalar_action_reindex_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindex_mul


/-!
The pairing of two sections of the blowup equals the pairing of two sections of the direct sum when
the pairings of all orders of their coefficient families agree.
-/

public section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

theorem weight_mul_of_weight
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (du w w' : ℤ) (x y : coneBulkCompletedAlgebra data)
    (hx : ∀ β ν z k, coeffS z k (coneBulkCoefficient data β ν x) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w)
    (hy : ∀ β ν z k, coeffS z k (coneBulkCoefficient data β ν y) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w') :
    ∀ β ν z k, coeffS z k (coneBulkCoefficient data β ν (x * y)) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w + w' := by
  classical
  intro β ν z k hne
  rw [coneBulkCoefficient_mul data x y β ν] at hne
  simp only [map_sum, map_zsmul] at hne
  obtain ⟨e', he'mem, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨p, hpmem, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  obtain ⟨s, hsmem, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  let A := coneBulkCoefficient data e'.1 (p.1, s) x
  let B := coneBulkCoefficient data e'.2 (p.2, ν.2 \ s) y
  have hABne : coeffS z k (A * B) ≠ 0 := by
    intro h0
    exact hne3 (by rw [h0, smul_zero])
  have hSAB := hS A B z k
  have hsumne : (∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
      coeffS q.1 a A * coeffS q.2 (k - a) B) ≠ 0 := by
    intro h0
    exact hABne (by rw [hSAB.2, h0])
  have hexa : ∃ a : ℤ, (∑ q ∈ Finset.antidiagonal z,
      coeffS q.1 a A * coeffS q.2 (k - a) B) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hsumne (finsum_eq_zero_of_forall_eq_zero hcon)
  obtain ⟨a, ha⟩ := hexa
  obtain ⟨q, hqmem, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hQA : coeffS q.1 a A ≠ 0 := fun h0 => hqne (by rw [h0, zero_mul])
  have hQB : coeffS q.2 (k - a) B ≠ 0 := fun h0 => hqne (by rw [h0, mul_zero])
  have hxA := hx e'.1 (p.1, s) q.1 a hQA
  have hyB := hy e'.2 (p.2, ν.2 \ s) q.2 (k - a) hQB
  have he'eq : e'.1 + e'.2 = β := Finset.mem_antidiagonal.mp he'mem
  have hpeq : p.1 + p.2 = ν.1 := Finset.mem_antidiagonal.mp hpmem
  have hseq : s ⊆ ν.2 := Finset.mem_powerset.mp hsmem
  have hqeq : q.1 + q.2 = z := Finset.mem_antidiagonal.mp hqmem
  have hEadd : E (p.1, s) + E (p.2, ν.2 \ s) = E ν := by
    have h := (enumerationExponent_add_eq_iff d e ν (p.1, s) (p.2, ν.2 \ s)).mpr
      ⟨hpeq, hseq, rfl⟩
    simpa only [hE] using h
  have hdeg : degM β = degM e'.1 + degM e'.2 := by
    rw [← map_add, he'eq]
  have hEsum : (E ν).sum (fun j m => (m : ℤ) * θ j) =
      (E (p.1, s)).sum (fun j m => (m : ℤ) * θ j) +
        (E (p.2, ν.2 \ s)).sum (fun j m => (m : ℤ) * θ j) := by
    rw [← hEadd]
    exact Finsupp.sum_add_index' (fun j => by simp) (fun j a b => by simp [add_mul])
  have hzcast : (z : ℤ) = (q.1 : ℤ) + (q.2 : ℤ) := by
    exact_mod_cast hqeq.symm
  have hcombine :
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du =
        (degM e'.1 + (E (p.1, s)).sum (fun j m => (m : ℤ) * θ j) +
            2 * (q.1 : ℤ) + a * du) +
          (degM e'.2 + (E (p.2, ν.2 \ s)).sum (fun j m => (m : ℤ) * θ j) +
            2 * (q.2 : ℤ) + (k - a) * du) := by
    rw [hdeg, hEsum, hzcast]
    ring
  rw [hcombine, hxA, hyB]


theorem exists_coordinates_of_comparison
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ)
    (hdu : du < 0)
    (hreal : ∀ (w : ℤ) (p : ℕ → ℤ → M → Idx[d] → ℂ), (∀ z k β ν, p z k β ν ≠ 0 →
        degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w) →
      ∃ x : coneBulkCompletedAlgebra data, ∀ z k β ν,
        coeffS z k (coneBulkCoefficient data β ν x) = p z k β ν)
    (Ct : Set L) (sub : L →+ L × ℤ) (hsub : Function.Injective sub)
    (hsubC : ∀ x ∈ Ct, (sub x).1 ∈ Set.range val)
    (hsubwt : ∀ x, wt (sub x).1 + (sub x).2 * du = wt x)
    (chamber : L × ℤ → Prop) (hchamber : ∀ l, chamber l ↔ l.1 ∈ Ct ∧ l.2 = 0)
    (chamberDegree : L × ℤ → ℤ)
    (Xt X C : SmoothProjectiveComplexVariety) {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) L J chamber chamberDegree θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) L J (fun l => l.1 ∈ Set.range val)
        (fun l => wt l.1 + l.2 * du) θ)
      (fourierTargetPositivePiece (ComplexPoint C.over) L J (fun l => l.1 ∈ Set.range val)
        (fun l => wt l.1 + l.2 * du) θ) r)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → H[X]) (bZ : IZ → H[C])
    (t : ∀ i : IX ⊕ (Fin (r - 1) × IZ), (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (degT i : ℤ)) (G.2.1 (degT i : ℤ)) (G.2.2 (degT i : ℤ))).lim)
    (mT mB : IX ⊕ (Fin (r - 1) × IZ) → IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (hT : ∀ i, ∀ a : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (maps.blowup (degT i : ℤ) (t i)).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (mT i j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (mB i (.inl j))) • bX j)
    (hZ : ∀ i c β ν z k, ((maps.center c (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (mB i (.inr (c, j)))) • bZ j)
    (hcoord : ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
        (G.2.2 w)).lim),
      ∃ (c : IX ⊕ (Fin (r - 1) × IZ) → L → (J →₀ ℕ) → Polynomial ℂ)
        (cT cL : IX ⊕ (Fin (r - 1) × IZ) → L × ℤ → (J →₀ ℕ) → Polynomial ℂ)
        (vT : IX ⊕ (Fin (r - 1) × IZ) → L × ℤ → (J →₀ ℕ) → Polynomial H[Xt])
        (vX : IX ⊕ (Fin (r - 1) × IZ) → L × ℤ → (J →₀ ℕ) → Polynomial H[X])
        (vZ : IX ⊕ (Fin (r - 1) × IZ) → Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial H[C]),
        (∀ i, FourierChamberScalarWeight Ct wt θ (w - degT i) (c i) ∧
          FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) (cT i) ∧
          FourierCoefficientReindex (fun l => sub l) (c i) (cL i) ∧
          FourierChamberScalarAction (H := H[Xt]) θ (cT i) (maps.blowup (degT i : ℤ) (t i)).val
            (vT i) ∧
          FourierChamberScalarAction (H := H[X]) θ (cL i) (maps.base (degT i : ℤ) (t i)).val
            (vX i) ∧
          ∀ a, FourierChamberScalarAction (H := H[C]) θ (cL i)
            (maps.center a (degT i : ℤ) (t i)).val (vZ i a)) ∧
        (maps.blowup w x).val = ∑ i, vT i ∧ (maps.base w x).val = ∑ i, vX i ∧
        ∀ a, (maps.center a w x).val = ∑ i, vZ i a)
    (w : ℤ) (f : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) (u : L × ℤ → (J →₀ ℕ) → Polynomial H[X])
    (h : Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial H[C])
    (hc : LaurentFourierComparison maps (fun l => sub l.1) {l | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ w f u h) :
    ∃ y : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data,
      (∀ i β ν z k, coeffS z k (coneBulkCoefficient data β ν (y i)) ≠ 0 →
        degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w - degT i) ∧
      (∀ β ν z k, (f (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, y i * mT i j)) • bT j) ∧
      (∀ β ν z k, (u (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, y i * mB i (.inl j))) • bX j) ∧
      (∀ c β ν z k, (h c (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
          (∑ i, y i * mB i (.inr (c, j)))) • bZ j) ∧
      (∀ l m, f l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) ∧
      (∀ l m, u l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) ∧
      ∀ c l m, h c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
  classical
  obtain ⟨n, uu, tx, σ, af, sT, sB, sZ, hcprops, hf, hu, hh⟩ :=
    (laurentFourierComparison_iff maps (fun l : L × ℤ => sub l.1)
      {l | l.1 ∈ Set.range val} (fun l => wt l.1 + l.2 * du) θ w f u h).mp hc
  have hσ_wt : ∀ a : Fin n, FourierChamberScalarWeight {l : L × ℤ | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ (w - uu a) (σ a) := fun a => (hcprops a).1
  have haf_re : ∀ a : Fin n, FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
      (maps.blowup (uu a) (tx a)).val (af a) := fun a => (hcprops a).2.1
  have hσ_actT : ∀ a, FourierChamberScalarAction (H := H[Xt]) θ (σ a) (af a) (sT a) :=
    fun a => (hcprops a).2.2.1
  have hσ_actB : ∀ a, FourierChamberScalarAction (H := H[X]) θ (σ a)
      (maps.base (uu a) (tx a)).val (sB a) := fun a => (hcprops a).2.2.2.1
  have hσ_actZ : ∀ a c, FourierChamberScalarAction (H := H[C]) θ (σ a)
      (maps.center c (uu a) (tx a)).val (sZ c a) :=
    fun a c => (hcprops a).2.2.2.2 c
  choose c cT cL vT vX vZ hcoordBody using fun a : Fin n => hcoord (uu a) (tx a)
  have hc_wt : ∀ a i, FourierChamberScalarWeight Ct wt θ (uu a - degT i) (c a i) :=
    fun a i => ((hcoordBody a).1 i).1
  have hcT_re : ∀ a i, FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) (c a i) (cT a i) :=
    fun a i => ((hcoordBody a).1 i).2.1
  have hcL_re : ∀ a i, FourierCoefficientReindex sub (c a i) (cL a i) :=
    fun a i => ((hcoordBody a).1 i).2.2.1
  have hactT_frame : ∀ a i, FourierChamberScalarAction (H := H[Xt]) θ (cT a i)
      (maps.blowup (degT i : ℤ) (t i)).val (vT a i) :=
    fun a i => ((hcoordBody a).1 i).2.2.2.1
  have hactX_frame : ∀ a i, FourierChamberScalarAction (H := H[X]) θ (cL a i)
      (maps.base (degT i : ℤ) (t i)).val (vX a i) :=
    fun a i => ((hcoordBody a).1 i).2.2.2.2.1
  have hactZ_frame : ∀ a i c', FourierChamberScalarAction (H := H[C]) θ (cL a i)
      (maps.center c' (degT i : ℤ) (t i)).val (vZ a i c') :=
    fun a i c' => ((hcoordBody a).1 i).2.2.2.2.2 c'
  have hsumT : ∀ a, (maps.blowup (uu a) (tx a)).val = ∑ i, vT a i :=
    fun a => (hcoordBody a).2.1
  have hsumX : ∀ a, (maps.base (uu a) (tx a)).val = ∑ i, vX a i :=
    fun a => (hcoordBody a).2.2.1
  have hsumZ : ∀ a c', (maps.center c' (uu a) (tx a)).val = ∑ i, vZ a i c' :=
    fun a c' => (hcoordBody a).2.2.2 c'
  have hθodd : ∀ n, Odd (θ (e n)) ↔ Odd (d n) := by
    intro n
    rw [hθ n, Int.odd_sub]
    simp only [Int.odd_iff, Int.even_iff, Nat.odd_iff]
    omega
  have hrangeE : ∀ m : J →₀ ℕ, m ∈ Set.range E ↔ ∀ j, Odd (θ j) → m j ≤ 1 := by
    intro m
    have h := mem_range_enumerationExponent_iff d e m
    simp only [← hE] at h
    refine h.trans ⟨fun h1 j hj => ?_, fun h1 n hn => h1 _ ((hθodd n).mpr hn)⟩
    obtain ⟨n, rfl⟩ := e.surjective j
    exact h1 n ((hθodd n).mp hj)
  have hsgn_sq : ∀ ν, sgn ν * sgn ν = 1 := by
    intro ν
    rw [hsgn ν]
    simp only [bulkKoszulSign]
    rw [← mul_pow]
    norm_num
  have hsgn_sqC : ∀ ν, ((sgn ν : ℂ) * (sgn ν : ℂ)) = 1 := by
    intro ν
    have h := congrArg (Int.cast : ℤ → ℂ) (hsgn_sq ν)
    simpa using h
  have hσ_coord : ∀ a : Fin n, ∃ s : coneBulkCompletedAlgebra data,
      ∀ z k β ν, coeffS z k (coneBulkCoefficient data β ν s) =
        (sgn ν : ℂ) * ((σ a (val β, k) (E ν)).coeff z) := by
    intro a
    refine hreal (w - uu a)
      (fun z k β ν => (sgn ν : ℂ) * ((σ a (val β, k) (E ν)).coeff z)) ?_
    intro z k β ν hne
    have hcoeffne : (σ a (val β, k) (E ν)).coeff z ≠ 0 := by
      intro h0
      apply hne
      rw [h0, mul_zero]
    have hiff := (fourierChamberScalarWeight_iff {l : L × ℤ | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ (w - uu a) (σ a)).mp (hσ_wt a)
    have hwtσ := hiff.2 (val β, k) (E ν) z hcoeffne
    rw [hwt β] at hwtσ
    linarith
  choose s hs using hσ_coord
  have hswt : ∀ a β ν z k, coeffS z k (coneBulkCoefficient data β ν (s a)) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du =
        w - uu a := by
    intro a β ν z k hne
    have hcoeffne : (σ a (val β, k) (E ν)).coeff z ≠ 0 := by
      intro h0
      apply hne
      rw [hs a z k β ν, h0, mul_zero]
    have hiff := (fourierChamberScalarWeight_iff {l : L × ℤ | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ (w - uu a) (σ a)).mp (hσ_wt a)
    have hwtσ := hiff.2 (val β, k) (E ν) z hcoeffne
    rw [hwt β] at hwtσ
    linarith
  have hcoeff_fibre : ∀ (v : L → (J →₀ ℕ) → Polynomial ℂ)
      (ov : L × ℤ → (J →₀ ℕ) → Polynomial ℂ),
      FourierCoefficientReindex sub v ov →
      ∀ (p : L × ℤ) (m : J →₀ ℕ) (z : ℕ),
        (ov p m).coeff z ≠ 0 → ∃ l : L, sub l = p ∧ (v l m).coeff z ≠ 0 := by
    intro v ov hv p m z hne
    have hsum := fourierCoefficientReindex_eq_sum_fibre hv p m
    have hcoeffsum : ((∑ l ∈ (fourierCoefficientReindex_fibre_finite hv p m).toFinset,
        v l m).coeff z) ≠ 0 := by
      rw [← hsum]
      exact hne
    rw [Polynomial.finsetSum_coeff] at hcoeffsum
    obtain ⟨l, hlF, hlne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeffsum
    rw [Set.Finite.mem_toFinset] at hlF
    exact ⟨l, hlF.1, hlne⟩
  have hg_coord : ∀ a i, ∃ g : coneBulkCompletedAlgebra data,
      ∀ z k β ν, coeffS z k (coneBulkCoefficient data β ν g) =
        (sgn ν : ℂ) * ((cL a i (val β, k) (E ν)).coeff z) := by
    intro a i
    refine hreal (uu a - degT i)
      (fun z k β ν => (sgn ν : ℂ) * ((cL a i (val β, k) (E ν)).coeff z)) ?_
    intro z k β ν hne
    have hcoeffne : (cL a i (val β, k) (E ν)).coeff z ≠ 0 := by
      intro h0
      apply hne
      rw [h0, mul_zero]
    obtain ⟨l, hsl, hlne⟩ :=
      hcoeff_fibre (c a i) (cL a i) (hcL_re a i) (val β, k) (E ν) z hcoeffne
    have hiff := (fourierChamberScalarWeight_iff Ct wt θ (uu a - degT i) (c a i)).mp (hc_wt a i)
    have hwtc := hiff.2 l (E ν) z hlne
    have hsub1 : (sub l).1 = val β := congrArg Prod.fst hsl
    have hsub2 : (sub l).2 = k := congrArg Prod.snd hsl
    have hwtl := hsubwt l
    rw [hsub1, hsub2, hwt β] at hwtl
    linarith
  choose g hg using hg_coord
  have hgwt : ∀ a i β ν z k, coeffS z k (coneBulkCoefficient data β ν (g a i)) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du =
        uu a - degT i := by
    intro a i β ν z k hne
    have hcoeffne : (cL a i (val β, k) (E ν)).coeff z ≠ 0 := by
      intro h0
      apply hne
      rw [hg a i z k β ν, h0, mul_zero]
    obtain ⟨l, hsl, hlne⟩ :=
      hcoeff_fibre (c a i) (cL a i) (hcL_re a i) (val β, k) (E ν) z hcoeffne
    have hiff := (fourierChamberScalarWeight_iff Ct wt θ (uu a - degT i) (c a i)).mp (hc_wt a i)
    have hwtc := hiff.2 l (E ν) z hlne
    have hsub1 : (sub l).1 = val β := congrArg Prod.fst hsl
    have hsub2 : (sub l).2 = k := congrArg Prod.snd hsl
    have hwtl := hsubwt l
    rw [hsub1, hsub2, hwt β] at hwtl
    linarith
  let y : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data :=
    fun i => ∑ a : Fin n, s a * g a i
  have hy_weight : ∀ i β ν z k, coeffS z k (coneBulkCoefficient data β ν (y i)) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du =
        w - degT i := by
    intro i β ν z k hne
    have hsum_eq : coeffS z k (coneBulkCoefficient data β ν (y i)) =
        ∑ a : Fin n, coeffS z k (coneBulkCoefficient data β ν (s a * g a i)) := by
      dsimp only [y]
      simp only [map_sum]
    rw [hsum_eq] at hne
    obtain ⟨a, -, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hw := weight_mul_of_weight data coeffS hS val hval hvadd e θ hθ E hE du
      (w - uu a) (uu a - degT i) (s a) (g a i)
      (fun β' ν' z' k' h' => hswt a β' ν' z' k' h')
      (fun β' ν' z' k' h' => hgwt a i β' ν' z' k' h')
      β ν z k hane
    rw [show (w - uu a) + (uu a - degT i) = w - (degT i : ℤ) by ring] at hw
    exact hw
  have scalar_support : ∀ {H0 : Type} [Ring H0] [Algebra ℂ H0]
      {c0 : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
      {v0 out0 : (L × ℤ) → (J →₀ ℕ) → Polynomial H0},
      FourierChamberScalarAction θ c0 v0 out0 →
      (∀ l m, c0 l m ≠ 0 → l.1 ∈ Set.range val) →
      (∀ l m, v0 l m ≠ 0 → l.1 ∈ Set.range val) →
      ∀ l m, out0 l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro H0 _ _ c0 v0 out0 hact hc0 hv0 l m hne
    by_contra hg
    have hspec := fourierChamberScalarAction_spec θ c0 v0 out0 hact l m
    have hzero : out0 l m = 0 := by
      rw [hspec.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro t
      by_contra ht
      split_ifs at ht with hcond
      · have hcne : c0 t.1.1 t.1.2 ≠ 0 := by
          intro h0
          apply ht
          rw [h0, Polynomial.map_zero, zero_mul, smul_zero]
        have hvne : v0 t.2.1 t.2.2 ≠ 0 := by
          intro h0
          apply ht
          rw [h0, mul_zero, smul_zero]
        apply hg
        obtain ⟨β1, hβ1⟩ := hc0 _ _ hcne
        obtain ⟨β2, hβ2⟩ := hv0 _ _ hvne
        constructor
        · refine ⟨β1 + β2, ?_⟩
          have hfst : t.1.1.1 + t.2.1.1 = l.1 := congrArg Prod.fst hcond.1
          rw [hvadd, hβ1, hβ2, hfst]
        · exact (hrangeE m).mpr hcond.2.2
      · exact absurd rfl ht
    exact hne hzero
  have hcL_supp : ∀ a i l m, cL a i l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a i l m hne
    obtain ⟨x, hxl, hxcne⟩ := fourierCoefficientReindex_apply_ne_zero (hcL_re a i) hne
    have hiff := (fourierChamberScalarWeight_iff Ct wt θ (uu a - degT i) (c a i)).mp (hc_wt a i)
    have hnot : ¬ (x ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) := fun hc => hxcne (hiff.1 x m hc)
    have hxC : x ∈ Ct := by
      by_contra hx
      exact hnot (Or.inl hx)
    have hoddm : ∀ j, Odd (θ j) → m j ≤ 1 := by
      intro j hj
      by_contra hgt
      exact hnot (Or.inr ⟨j, hj, Nat.lt_of_not_le hgt⟩)
    rw [← hxl]
    exact ⟨hsubC x hxC, (hrangeE m).mpr hoddm⟩
  have hσ_supp : ∀ a l m, σ a l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a l m hne
    have hiff := (fourierChamberScalarWeight_iff {l : L × ℤ | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ (w - uu a) (σ a)).mp (hσ_wt a)
    have hnot : ¬ (l ∉ {l : L × ℤ | l.1 ∈ Set.range val} ∨
        ∃ j, Odd (θ j) ∧ 1 < m j) := fun hc => hne (hiff.1 l m hc)
    have hl : l.1 ∈ Set.range val := by
      by_contra h1
      exact hnot (Or.inl h1)
    have hoddm : ∀ j, Odd (θ j) → m j ≤ 1 := by
      intro j hj
      by_contra hgt
      exact hnot (Or.inr ⟨j, hj, Nat.lt_of_not_le hgt⟩)
    exact ⟨hl, (hrangeE m).mpr hoddm⟩
  have haf_supp : ∀ a l m, af a l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a l m hne
    obtain ⟨d, hd, hdne⟩ := fourierCoefficientReindex_apply_ne_zero (haf_re a) hne
    have hsupp := support_of_mem_fourierTargetPositivePiece
      (maps.blowup (uu a) (tx a)).property d m hdne
    have hdC : d.1 ∈ Ct := ((hchamber d).mp hsupp.1).1
    refine ⟨?_, (hrangeE m).mpr hsupp.2⟩
    rw [← hd]
    exact hsubC d.1 hdC
  have haF_ex : ∀ i : IX ⊕ (Fin (r - 1) × IZ),
      ∃ aF : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
        FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
          (maps.blowup (degT i : ℤ) (t i)).val aF := by
    intro i
    obtain ⟨aF, haF, -⟩ := exists_reindex_of_chamber Ct sub hsub
      (maps.blowup (degT i : ℤ) (t i)).val
      (fun l m hne => by
        have hsupp := support_of_mem_fourierTargetPositivePiece
          (maps.blowup (degT i : ℤ) (t i)).property l m hne
        exact (hchamber l).mp hsupp.1)
    exact ⟨aF, haF⟩
  choose aF haF_re using haF_ex
  have haF_coeff : ∀ i β ν z k, (aF i (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (mT i j)) • bT j :=
    fun i => hT i (aF i) (haF_re i)
  have haF_supp : ∀ i l m, aF i l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro i l m hne
    obtain ⟨d, hd, hdne⟩ := fourierCoefficientReindex_apply_ne_zero (haF_re i) hne
    have hsupp := support_of_mem_fourierTargetPositivePiece
      (maps.blowup (degT i : ℤ) (t i)).property d m hdne
    have hdC : d.1 ∈ Ct := ((hchamber d).mp hsupp.1).1
    refine ⟨?_, (hrangeE m).mpr hsupp.2⟩
    rw [← hd]
    exact hsubC d.1 hdC
  have hvF_snd : ∀ i (l : L) (k : ℤ) (m : J →₀ ℕ),
      k ≠ 0 → (maps.blowup (degT i : ℤ) (t i)).val (l, k) m = 0 := by
    intro i l k m hk
    by_contra hne
    have hsupp := support_of_mem_fourierTargetPositivePiece
      (maps.blowup (degT i : ℤ) (t i)).property (l, k) m hne
    exact hk ((hchamber (l, k)).mp hsupp.1).2
  have hbaseF_supp : ∀ i l m,
      (maps.base (degT i : ℤ) (t i)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro i l m hne
    have hsupp := support_of_mem_fourierTargetPositivePiece
      (maps.base (degT i : ℤ) (t i)).property l m hne
    exact ⟨hsupp.1, (hrangeE m).mpr hsupp.2⟩
  have hcenterF_supp : ∀ i c' l m,
      (maps.center c' (degT i : ℤ) (t i)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro i c' l m hne
    have hsupp := support_of_mem_fourierTargetPositivePiece
      (maps.center c' (degT i : ℤ) (t i)).property l m hne
    exact ⟨hsupp.1, (hrangeE m).mpr hsupp.2⟩
  have hcT_supp : ∀ a i (x : L × ℤ) m, x.2 ≠ 0 → cT a i x m = 0 := by
    intro a i x m hx
    apply fourierCoefficientReindex_eq_zero (hcT_re a i)
    intro d hd
    exfalso
    apply hx
    have := congrArg Prod.snd hd
    simpa using this.symm
  have hvT_snd : ∀ a i (l : L) (k : ℤ) (m : J →₀ ℕ),
      k ≠ 0 → vT a i (l, k) m = 0 := by
    intro a i l k m hk
    refine fourierChamberScalarBasis_action_apply_eq_zero_of_snd_ne_zero
      (C := ⊤) (theta := θ) (s := cT a i)
      (a := (maps.blowup (degT i : ℤ) (t i)).val) (v := vT a i)
      (fun x mm hx => ?_) (fun x mm hx => ?_) (hactT_frame a i) hk m
    · rcases hx with h2 | h1
      · exact hcT_supp a i x mm h2
      · exact absurd (by simp) h1
    · rcases hx with h2 | h1
      · exact hvF_snd i x.1 x.2 mm h2
      · exact absurd (by simp) h1
  have haOut_ex : ∀ a i,
      ∃ aOut : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
        FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (vT a i) aOut ∧
        FourierChamberScalarAction θ (cL a i) (aF i) aOut := by
    intro a i
    exact HodgeAtoms.fourierChamberScalarAction_reindex_sub sub hsub θ
      (hcT_re a i) (hcL_re a i) (hactT_frame a i) (hvF_snd i) (hvT_snd a i) (haF_re i)
  choose aOut haOut_pair using haOut_ex
  have haOut_re : ∀ a i, FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
      (vT a i) (aOut a i) := fun a i => (haOut_pair a i).1
  have haOut_act : ∀ a i, FourierChamberScalarAction θ (cL a i) (aF i) (aOut a i) :=
    fun a i => (haOut_pair a i).2
  have hcL_coeff_formula : ∀ a i β ν z k,
      (cL a i (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (g a i)) := by
    intro a i β ν z k
    rw [hg a i z k β ν]
    rw [← mul_assoc, hsgn_sqC ν, one_mul]
  have hσ_coeff_formula : ∀ a β ν z k,
      (σ a (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (s a)) := by
    intro a β ν z k
    rw [hs a z k β ν]
    rw [← mul_assoc, hsgn_sqC ν, one_mul]
  have haOut_coeff : ∀ a i β ν z k,
      (aOut a i (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k
          (coneBulkCoefficient data β ν (g a i * mT i j)) • bT j := by
    intro a i
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bT (g a i) (fun j => mT i j) (cL a i) (aF i) (aOut a i)
      (haOut_act a i) ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hcL_coeff_formula a i β ν z k
    · intro β ν z k
      exact haF_coeff i β ν z k
    · intro l m hne
      exact hcL_supp a i l m hne
    · intro l m hne
      exact haF_supp i l m hne
  have haf_sum_eq : ∀ a : Fin n, af a = ∑ i, aOut a i := by
    intro a
    have hsum_re : FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
        (∑ i : IX ⊕ (Fin (r - 1) × IZ), vT a i) (∑ i, aOut a i) :=
      fourierCoefficientReindex_sum (fun l : L × ℤ => sub l.1) Finset.univ
        (fun i => vT a i) (fun i => aOut a i) (fun i _ => haOut_re a i)
    have haf_re_sum : FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
        (∑ i : IX ⊕ (Fin (r - 1) × IZ), vT a i) (af a) := by
      rw [← hsumT a]
      exact haf_re a
    exact (fourierCoefficientReindex_unique hsum_re haf_re_sum).symm
  have haf_coeff : ∀ a β ν z k,
      (af a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, g a i * mT i j)) • bT j := by
    intro a β ν z k
    have hval : (af a (val β, k) (E ν)).coeff z =
        ∑ i, (aOut a i (val β, k) (E ν)).coeff z := by
      rw [haf_sum_eq a]
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [haOut_coeff a]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    simp only [map_sum]
  have hsT_coeff : ∀ a β ν z k,
      (sT a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k
          (coneBulkCoefficient data β ν (s a * (∑ i, g a i * mT i j))) • bT j := by
    intro a
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bT (s a) (fun j => ∑ i, g a i * mT i j)
      (σ a) (af a) (sT a) (hσ_actT a) ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hσ_coeff_formula a β ν z k
    · intro β ν z k
      exact haf_coeff a β ν z k
    · intro l m hne
      exact hσ_supp a l m hne
    · intro l m hne
      exact haf_supp a l m hne
  have hsum_ring_T : ∀ (a : Fin n) (j : IX ⊕ (Fin (r - 1) × IZ)),
      s a * (∑ i, g a i * mT i j) = ∑ i, (s a * g a i) * mT i j := by
    intro a j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
  have hsum_ring_T2 : ∀ j : IX ⊕ (Fin (r - 1) × IZ),
      ∑ a : Fin n, s a * (∑ i, g a i * mT i j) = ∑ i, y i * mT i j := by
    intro j
    simp_rw [hsum_ring_T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]
    rw [Finset.sum_mul]
  have hf_coeff : ∀ β ν z k,
      (f (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, y i * mT i j)) • bT j := by
    intro β ν z k
    have hval : (f (val β, k) (E ν)).coeff z =
        ∑ a : Fin n, (sT a (val β, k) (E ν)).coeff z := by
      rw [hf]
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [hsT_coeff]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    rw [← hsum_ring_T2 j]
    simp only [map_sum]
  have hvX_supp : ∀ a i l m, vX a i l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a i l m hne
    exact scalar_support (hactX_frame a i)
      (fun l m h => (hcL_supp a i l m h).1)
      (fun l m h => (hbaseF_supp i l m h).1) l m hne
  have hbase_supp : ∀ a l m, (maps.base (uu a) (tx a)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a l m hne
    rw [hsumX a] at hne
    simp only [Finset.sum_apply] at hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hvX_supp a i l m hi
  have hvX_coeff : ∀ a i β ν z k,
      (vX a i (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IX, coeffS z k
          (coneBulkCoefficient data β ν (g a i * mB i (.inl j))) • bX j := by
    intro a i
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bX (g a i) (fun j : IX => mB i (.inl j))
      (cL a i) (maps.base (degT i : ℤ) (t i)).val (vX a i)
      (hactX_frame a i) ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hcL_coeff_formula a i β ν z k
    · intro β ν z k
      exact hX i β ν z k
    · intro l m hne
      exact hcL_supp a i l m hne
    · intro l m hne
      exact hbaseF_supp i l m hne
  have hbase_coeff : ∀ a β ν z k,
      ((maps.base (uu a) (tx a)).val (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IX, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, g a i * mB i (.inl j))) • bX j := by
    intro a β ν z k
    have hval : ((maps.base (uu a) (tx a)).val (val β, k) (E ν)).coeff z =
        ∑ i, (vX a i (val β, k) (E ν)).coeff z := by
      rw [hsumX a]
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [hvX_coeff a]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    simp only [map_sum]
  have hsB_coeff : ∀ a β ν z k,
      (sB a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IX, coeffS z k
          (coneBulkCoefficient data β ν (s a * (∑ i, g a i * mB i (.inl j)))) • bX j := by
    intro a
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bX (s a) (fun j : IX => ∑ i, g a i * mB i (.inl j))
      (σ a) (maps.base (uu a) (tx a)).val (sB a)
      (hσ_actB a) ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hσ_coeff_formula a β ν z k
    · intro β ν z k
      exact hbase_coeff a β ν z k
    · intro l m hne
      exact hσ_supp a l m hne
    · intro l m hne
      exact hbase_supp a l m hne
  have hsum_ring_B : ∀ (a : Fin n) (j : IX),
      s a * (∑ i, g a i * mB i (.inl j)) =
        ∑ i, (s a * g a i) * mB i (.inl j) := by
    intro a j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
  have hsum_ring_B2 : ∀ j : IX,
      ∑ a : Fin n, s a * (∑ i, g a i * mB i (.inl j)) =
        ∑ i, y i * mB i (.inl j) := by
    intro j
    simp_rw [hsum_ring_B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]
    rw [Finset.sum_mul]
  have hu_coeff : ∀ β ν z k,
      (u (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IX, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, y i * mB i (.inl j))) • bX j := by
    intro β ν z k
    have hval : (u (val β, k) (E ν)).coeff z =
        ∑ a : Fin n, (sB a (val β, k) (E ν)).coeff z := by
      rw [hu]
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [hsB_coeff]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    rw [← hsum_ring_B2 j]
    simp only [map_sum]
  have hvZ_supp : ∀ a i c' l m, vZ a i c' l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a i c' l m hne
    exact scalar_support (hactZ_frame a i c')
      (fun l m h => (hcL_supp a i l m h).1)
      (fun l m h => (hcenterF_supp i c' l m h).1) l m hne
  have hcenter_supp : ∀ a c' l m, (maps.center c' (uu a) (tx a)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a c' l m hne
    rw [hsumZ a c'] at hne
    simp only [Finset.sum_apply] at hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hvZ_supp a i c' l m hi
  have hvZ_coeff : ∀ a i c' β ν z k,
      (vZ a i c' (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IZ, coeffS z k
          (coneBulkCoefficient data β ν (g a i * mB i (.inr (c', j)))) • bZ j := by
    intro a i c'
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bZ (g a i) (fun j : IZ => mB i (.inr (c', j)))
      (cL a i) (maps.center c' (degT i : ℤ) (t i)).val (vZ a i c')
      (hactZ_frame a i c') ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hcL_coeff_formula a i β ν z k
    · intro β ν z k
      exact hZ i c' β ν z k
    · intro l m hne
      exact hcL_supp a i l m hne
    · intro l m hne
      exact hcenterF_supp i c' l m hne
  have hcenter_coeff : ∀ a c' β ν z k,
      ((maps.center c' (uu a) (tx a)).val (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IZ, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, g a i * mB i (.inr (c', j)))) • bZ j := by
    intro a c' β ν z k
    have hval : ((maps.center c' (uu a) (tx a)).val (val β, k) (E ν)).coeff z =
        ∑ i, (vZ a i c' (val β, k) (E ν)).coeff z := by
      rw [hsumZ a c']
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [hvZ_coeff a]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    simp only [map_sum]
  have hsZ_coeff : ∀ a c' β ν z k,
      (sZ c' a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IZ, coeffS z k
          (coneBulkCoefficient data β ν
            (s a * (∑ i, g a i * mB i (.inr (c', j))))) • bZ j := by
    intro a c'
    refine coneBulk_scalarAction_coefficient data coeffS hS hbd val hval hvadd e θ hθodd
      E hE sgn hsgn bZ (s a) (fun j : IZ => ∑ i, g a i * mB i (.inr (c', j)))
      (σ a) (maps.center c' (uu a) (tx a)).val (sZ c' a)
      (hσ_actZ a c') ?_ ?_ ?_ ?_
    · intro β ν z k
      exact hσ_coeff_formula a β ν z k
    · intro β ν z k
      exact hcenter_coeff a c' β ν z k
    · intro l m hne
      exact hσ_supp a l m hne
    · intro l m hne
      exact hcenter_supp a c' l m hne
  have hsum_ring_Z : ∀ (a : Fin n) (c' : Fin (r - 1)) (j : IZ),
      s a * (∑ i, g a i * mB i (.inr (c', j))) =
        ∑ i, (s a * g a i) * mB i (.inr (c', j)) := by
    intro a c' j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
  have hsum_ring_Z2 : ∀ (c' : Fin (r - 1)) (j : IZ),
      ∑ a : Fin n, s a * (∑ i, g a i * mB i (.inr (c', j))) =
        ∑ i, y i * mB i (.inr (c', j)) := by
    intro c' j
    simp_rw [hsum_ring_Z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]
    rw [Finset.sum_mul]
  have hZ_coeff : ∀ c' β ν z k,
      (h c' (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j : IZ, coeffS z k
          (coneBulkCoefficient data β ν (∑ i, y i * mB i (.inr (c', j)))) • bZ j := by
    intro c' β ν z k
    have hval : (h c' (val β, k) (E ν)).coeff z =
        ∑ a : Fin n, (sZ c' a (val β, k) (E ν)).coeff z := by
      rw [hh c']
      simp only [Finset.sum_apply]
      rw [Polynomial.finsetSum_coeff]
    rw [hval]
    simp_rw [hsZ_coeff]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    rw [← hsum_ring_Z2 c' j]
    simp only [map_sum]
  have hsT_supp : ∀ a l m, sT a l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a l m hne
    exact scalar_support (hσ_actT a)
      (fun l m h => (hσ_supp a l m h).1)
      (fun l m h => (haf_supp a l m h).1) l m hne
  have hsB_supp : ∀ a l m, sB a l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro a l m hne
    exact scalar_support (hσ_actB a)
      (fun l m h => (hσ_supp a l m h).1)
      (fun l m h => (hbase_supp a l m h).1) l m hne
  have hsZ_supp : ∀ c' a l m, sZ c' a l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro c' a l m hne
    exact scalar_support (hσ_actZ a c')
      (fun l m h => (hσ_supp a l m h).1)
      (fun l m h => (hcenter_supp a c' l m h).1) l m hne
  have hf_supp : ∀ l m, f l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    rw [hf] at hne
    simp only [Finset.sum_apply] at hne
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hsT_supp a l m ha
  have hu_supp : ∀ l m, u l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m hne
    rw [hu] at hne
    simp only [Finset.sum_apply] at hne
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hsB_supp a l m ha
  have hz_supp : ∀ c' l m, h c' l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro c' l m hne
    rw [hh c'] at hne
    simp only [Finset.sum_apply] at hne
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hsZ_supp c' a l m ha
  refine ⟨y, hy_weight, hf_coeff, hu_coeff, hZ_coeff, hf_supp, hu_supp, hz_supp⟩

end HodgeAtoms.BlowupCoefficientRings

