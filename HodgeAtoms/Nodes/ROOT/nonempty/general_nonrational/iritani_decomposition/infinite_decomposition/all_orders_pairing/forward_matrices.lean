module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.projection_isometry
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse
public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

open scoped Classical in
/-- A homogeneous blowup unit and signed readings of the two matrices imply
the forward comparison after a change of presentation of the coefficient ring. -/
theorem forward_comparison_of_graded_matrices
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
    {𝓡 : AlgCat ℂ} (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
    (hR : (⟨𝓡, cf⟩ : Σ' R : AlgCat ℂ, ℕ → ℤ → M → Idx[d] → R → ℂ) =
      ⟨coneBulkCompletedAlgebra data,
        fun z k β ν x => coeffS z k (coneBulkCoefficient data β ν x)⟩)
    (energy : M →+ ℕ) (hfin : ∀ b : ℕ, {β : M | energy β < b}.Finite)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ) (hdu : du < 0)
    (allowed : L × ℤ → Prop) (hallowed : ∀ l, allowed l ↔ l.1 ∈ Set.range val)
    (deg : L × ℤ → ℤ) (hdeg : ∀ l, deg l = wt l.1 + l.2 * du) (Ct : Set L) (sub : L → L × ℤ) (hsub : Function.Injective sub)
    (hsubC : ∀ x ∈ Ct, (sub x).1 ∈ Set.range val) (chamberDegree : L × ℤ → ℤ)
    (chamber : L × ℤ → Prop) (hchamber : ∀ l, chamber l ↔ l.1 ∈ Ct ∧ l.2 = 0)
    (Xt X C : SmoothProjectiveComplexVariety) {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) L J chamber
        chamberDegree θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
        deg θ)
      (fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
        deg θ) r)
    (grading : ℤ × ZMod 2 → Submodule ℤ (𝓡))
    [GradedRing grading]
    (hgr : ∀ w x, x ∈ grading w → ∀ β (ν : Idx[d]) z k,
      (cf z k β ν x) ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → H[X]) (bZ : IZ → H[C])
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (t : ∀ i : IX ⊕ (Fin (r - 1) × IZ), (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (degT i : ℤ)) (G.2.1 (degT i : ℤ)) (G.2.2 (degT i : ℤ))).lim)
    (bR : IX ⊕ (Fin (r - 1) × IZ) → IX ⊕ (Fin (r - 1) × IZ) → 𝓡)
    (hbR : ∀ i, bR i = Pi.basisFun 𝓡 _ i)
    (A Φ : Module.End (𝓡)
      (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)) (hA : IsUnit A)
    {gT : ℤ × ZMod 2 → AddSubgroup (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)}
    (hgT : ∀ w f, f ∈ gT w ↔ ∀ i, f i ∈ grading (w.1 - (degT i : ℤ), w.2 - par i))
    (hHomA : LinearMap.IsHomogeneous A gT gT 0)
    (hT : ∀ i, ∀ a : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (maps.blowup (degT i : ℤ) (t i)).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, (cf z k β ν
          (A (bR i) j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν
        (Φ (bR i) (.inl j))) • bX j)
    (hZ : ∀ i c β ν z k, ((maps.center c (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν
        (Φ (bR i) (.inr (c, j)))) • bZ j) :
    ∀ (w : ℤ) (f out : IX ⊕ (Fin (r - 1) × IZ) → 𝓡),
      (∀ i, ∃ p, f i ∈ grading (w - (degT i : ℤ), p)) →
    ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
      deg θ w)
    (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
      deg θ w)
    (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
      deg θ (w - r)),
      (∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν (f i)) • bT i) →
      (∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν
        (out (.inl i))) • bX i) →
      (∀ c β ν z k, ((vZ c).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν
        (out (.inr (c, i)))) • bZ i) →
      out = (Φ * Ring.inverse A) f →
      LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
        deg θ w vT.val vX.val (fun c => (vZ c).val) := by
  classical
  cases hR
  obtain rfl : deg = fun l => wt l.1 + l.2 * du := funext hdeg
  obtain rfl : chamber = fun l => l.1 ∈ Ct ∧ l.2 = 0 := funext fun l => propext (hchamber l)
  obtain rfl : bR = fun i => Pi.basisFun _ _ i := funext hbR
  obtain rfl : gT = (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) :=
    funext fun w => AddSubgroup.ext fun f =>
      (hgT w f).trans ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  haveI hD : DirectSum.Decomposition (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) :=
    HodgeAtoms.Nodes.Concepts.PiGradedDecomposition.piGradedDecomposition grading
      (fun i => ((degT i : ℤ), par i))
  have hInv : LinearMap.IsHomogeneous (Ring.inverse A) (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) 0 := homogeneous_ringInverse hHomA hA
  have hAinv : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, Ring.inverse A f i ∈ grading (w - (degT i : ℤ), p - par i) := by
    intro w p f hf i
    have h1 : Ring.inverse A f ∈ (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) ((w, p) + 0) := hInv.map_mem (x := f) (fun i _ => hf i)
    rw [add_zero] at h1
    exact h1 i (Set.mem_univ i)
  have hcmp := comparison_of_projections data coeffS hS hbd hfinz energy hfin val hval hvadd e θ hθ
    E hE sgn hsgn wt hwt du hdu allowed hallowed Ct sub hsub hsubC chamberDegree Xt X C maps
    grading hgr bT degT bX bZ par t A Φ hA hAinv hT hX hZ
  intro w f out hf vT vX vZ hvT hvX hvZ heq
  subst out
  exact hcmp w f hf vT vX vZ hvT hvX hvZ

end HodgeAtoms.BlowupCoefficientRings
