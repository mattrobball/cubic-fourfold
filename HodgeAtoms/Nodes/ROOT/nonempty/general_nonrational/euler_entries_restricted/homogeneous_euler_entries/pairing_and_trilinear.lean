module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.euler_operator_basis_independent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- For a homogeneous basis of `H^*(Y;C)`, each basis degree is at most `2 N`, and there is a class
of complementary degree `2 N - d_j` that pairs to `δ_{lj}` against the basis on the right. -/
theorem canonicalPoincarePairing_right_dual
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (d : Fin (L + 1) → ℕ)
    (hcoh : ∀ i, ∃ x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (d i),
      e i = DirectSum.of _ (d i) x)
    (j : Fin (L + 1)) :
    d j ≤ 2 * TopologicalSpace.dim Y.over.left ∧
      ∃ c : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over))
          (2 * TopologicalSpace.dim Y.over.left - d j),
        ∀ l, (canonicalPoincarePairing Y).1 (e l) (DirectSum.of _ _ c) =
          if l = j then 1 else 0 := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hB : (canonicalPoincarePairing Y).1 = (poincare_pairing N Y.over).choose := rfl
  obtain ⟨_, _, hzero, _, _, _, hdual, _⟩ := (poincare_pairing N Y.over).choose_spec
  rw [hB]
  obtain ⟨bd, ⟨_, h2, h3⟩, _⟩ := hdual e d hcoh
  obtain ⟨x, hx⟩ := h2 j
  refine ⟨?_, (-1 : ℂ) ^ d j • x, fun l => ?_⟩
  · by_contra hlt
    obtain ⟨y, hy⟩ := hcoh j
    have h0 := hzero (d j) (2 * N - d j) y x (by omega)
    rw [← hy, ← hx, h3 j j] at h0
    simp at h0
  · have hsmul : DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) k)
        (2 * N - d j) ((-1 : ℂ) ^ d j • x) =
        (-1 : ℂ) ^ d j • DirectSum.of _ (2 * N - d j) x :=
      (DirectSum.lof ℂ ℕ (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) k)
        _).map_smul _ x
    change (poincare_pairing N Y.over).choose (e l) (DirectSum.of _ (2 * N - d j) _) = _
    rw [hsmul, map_smul, ← hx, h3 j l, smul_eq_mul, ← mul_assoc, ← mul_pow]
    simp

/-- The trilinear map built on basis triples from the restricted correlator is the restricted
correlator itself. -/
theorem restrictedCorrelatorSeries_constr_apply
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1) (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (x y z : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
      restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e c))))) x y z =
      restrictedCorrelatorSeries Y A hA s m φ x y z := by
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let S := restrictedCorrelatorSeries Y A hA s m φ
  have hS : ∃ T : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] _, ∀ x y z, T x y z = S x y z := by
    let toHC := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    choose Tc hTc using fun (d : effectiveNumericalCurveClasses Y.structureMap)
        (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) =>
      exists_trilinear_restrictedProductCoefficient Y s m
        (fun j => toHC (restrictedBulkInsertion Y s φ j)) d ex
    have hcoef : ∀ (x y z : X) d ex,
        MvPowerSeries.coeff ex ((S x y z).coeff d) = Tc d ex (toHC x) (toHC y) (toHC z) := by
      intro x y z d ex
      rw [hTc]
      rfl
    refine exists_trilinear_of_slots S ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      (apply TauCeti.NovikovSeries.ext; intro d; ext ex
       simp [hcoef, TauCeti.NovikovSeries.coeff_add, TauCeti.NovikovSeries.coeff_smul])
  obtain ⟨T, hT⟩ := hS
  have hconstr : (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
      S (e a) (e b) (e c))))) = T := by
    refine e.ext fun a => e.ext fun c => e.ext fun d => ?_
    simp [hT]
  change (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
    S (e a) (e b) (e c))))) x y z = S x y z
  rw [hconstr, hT]

end HodgeAtoms
