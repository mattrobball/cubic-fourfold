module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Data.Finsupp.Interval
public import Mathlib.Data.Finset.Sort
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

local notation "D" => (effectiveNumericalCurveClasses Y.structureMap : Type)
local notation "S" => actualZBulkSeriesRing Y A hA L φ deg hφ hunit
local notation "J" => Fin (L + 1)

attribute [local irreducible] novikovRing zBulkSeriesRing

/-- The signed product rule in loop, effective curve and bulk coordinates. -/
theorem actualZBulkSignedNovikovCoefficient_mul [Finset.HasAntidiagonal D]
    (x y : S) (k : ℕ) (d : D) (m : J →₀ ℕ) (hm : TauCeti.OddSquarefree ε m) :
    let g := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)
    let label (a : ℕ) (u : D) (v : J →₀ ℕ) :=
      ((a, u), (Finsupp.ofSupportFinite (fun i : {i : J // Even (deg i)} => v i.1)
        (Set.finite_univ.subset (Set.subset_univ _)),
        Finset.univ.filter (fun i : {i : J // Odd (deg i)} => v i.1 ≠ 0)))
    let C (z : S) (a : ℕ) (u : D) (v : J →₀ ℕ) :=
      κ (2 * (a : ℤ) + g u + Finsupp.weight δ v) (label a u v) z
    C (x * y) k d m =
      ∑ p ∈ Finset.antidiagonal k, ∑ t ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
        (bulkKoszulSign (fun i => if decide (Odd (deg i)) then 1 else 0)
          ((v.1.toMultiset.sort ++ v.2.toMultiset.sort).get) : ℂ) *
        C x p.1 t.1 v.1 * C y p.2 t.2 v.2 := by
  intro g label C
  letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  let T := (zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).1.1
  let castR : S → T := fun z => Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) z eqR
  have hmul : castR (x * y) = castR x * castR y := by
    have aux (U V : RingCat) (h : U = V) (a b : U) :
        (h ▸ (a * b) : V) = (h ▸ a) * (h ▸ b) := by subst h; rfl
    exact aux _ _ eqR x y
  let dz : WithBot J → ℤ := fun i => Option.elim i 2 δ
  let Adm (K : WithBot J →₀ ℕ) := ∀ i : WithBot J, Option.elim i 0 ε = 1 → K i ≤ 1
  let B (z : T) (u : D) (K : WithBot J →₀ ℕ) (hK : Adm K) :=
    (zBulkSeriesCoefficient (R := Λ) nvPieces δ ε laws.1 laws.2
      (g u + Finsupp.weight dz K) K hK z).1.coeff u
  have coe (a : ℕ) (u : D) (v : J →₀ ℕ) (hv : TauCeti.OddSquarefree ε v)
      (i : J) : zBulkSignedExponent deg (label a u v) i = v i := by
    by_cases hi : Even (deg i)
    · rw [zBulkSignedExponent_even deg _ ⟨i, hi⟩]
      rfl
    · have ho := Nat.not_even_iff_odd.mp hi
      have hle := TauCeti.oddSquarefree_iff.mp hv i ho.natCast_zmod_two
      rw [zBulkSignedExponent_odd_apply deg _ ⟨i, ho⟩]
      simp only [label, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
  have readC (z : S) (a : ℕ) (u : D) (v : J →₀ ℕ) (hv : TauCeti.OddSquarefree ε v)
      (K : WithBot J →₀ ℕ) (hK : Adm K) (ha : K ⊥ = a) (hb : ∀ i : J, K i = v i) :
      C z a u v = B (castR z) u K hK := by
    have e : K = zBulkSignedExponent deg (label a u v) := by
      ext i
      cases i with
      | bot => rw [zBulkSignedExponent_bot]; exact ha
      | coe i => rw [coe a u v hv, hb]
    have hw : g u + Finsupp.weight dz K = 2 * (a : ℤ) + g u + Finsupp.weight δ v := by
      rw [qdmLoopWeight δ K a v ha hb]
      omega
    subst K
    unfold C B
    rw [actualZBulkSignedNovikovCoefficient_read, hw]
  have hg : ∀ w (r : Λ), r ∈ nvPieces w → ∀ u, r.1.coeff u ≠ 0 → g u = w := by
    intro w r hr u hu
    rw [actualNovikovPieces_def] at hr
    exact (TauCeti.NovikovSeries.mem_gradeBy_iff.mp (Submodule.mem_comap.mp hr))
      (TauCeti.NovikovSeries.mem_support.mpr hu)
  let I := zBulkSignedExponent deg (label k d m)
  have hI : Adm I := zBulkSignedExponent_admissible deg _
  have hk : I ⊥ = k := zBulkSignedExponent_bot deg _
  have hi := coe k d m hm
  rw [readC _ k d m hm I hI hk hi, hmul]
  unfold B
  refine (zBulkSeriesCoefficient_novikov_mul (M := D) (R := Λ) (energy :=
    energyOnEffectiveNumericalClasses Y.over.hom A) (Λ).val nvPieces g hg δ ε laws.1 laws.2
      (castR x) (castR y) d I hI).trans ?_
  conv_rhs =>
    enter [2, p]
    rw [Finset.sum_comm]
  apply qdmSubprofileSum I k m hk hi
  intro K p hp v hv ha hb hc hd
  have ev := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  have h₁ := hm.mono (show v.1 ≤ m by rw [← ev]; exact le_self_add)
  have h₂ := hm.mono (show v.2 ≤ m by rw [← ev]; exact le_add_self)
  have hK : Adm K.1 := fun i h => (Finset.mem_Iic.mp K.2 i).trans (hI i h)
  have hL : Adm (I - K.1) := fun i h => by
    rw [Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (hI i h)
  apply Finset.sum_congr rfl
  intro t _
  rw [readC x _ _ _ h₁ K.1 hK ha hc, readC y _ _ _ h₂ (I - K.1) hL hb hd,
    ← qdmLoopCrossSign deg K.1 (I - K.1) v.1 v.2 hc hd, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  <;> rfl

end HodgeAtoms
