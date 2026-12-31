module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.comparison_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.frame_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

/-- Simultaneous readings in a chamber frame determine the Laurent comparison on
arbitrary inputs. No parity or homogeneity of the proposed output is required. -/
theorem finiteSlice_comparison_of_frame_readings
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
    (hscalar : ∀ (u : ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ), FourierChamberScalarWeight Ct wt θ u c →
      ∃ cT cL, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) c cT ∧
        FourierCoefficientReindex sub c cL ∧
        ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
            (G.2.2 w)).lim),
          ∃ y : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u + w)) (G.2.1 (u + w))
              (G.2.2 (u + w))).lim,
            FourierChamberScalarAction (H := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) θ cT
              (maps.blowup w x).val (maps.blowup (u + w) y).val ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) θ cL
              (maps.base w x).val (maps.base (u + w) y).val ∧
            ∀ a, FourierChamberScalarAction (H := OrdinaryCohomologyRing (ComplexPoint C.over) ℂ) θ cL
              (maps.center a w x).val (maps.center a (u + w) y).val)
    (hframe : ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
        (G.2.2 w)).lim),
      ∃ c : (IX ⊕ (Fin (r - 1) × IZ)) → L → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight Ct wt θ (w - degT i) (c i)) ∧
        ∃ value : (IX ⊕ (Fin (r - 1) × IZ)) → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
          (∀ i, ∃ scalar, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) θ scalar
              (maps.blowup (degT i) (t i)).val (value i)) ∧
          (maps.blowup w x).val = ∑ i, value i)
    (hext : ∀ x y : coneBulkCompletedAlgebra data, (∀ β ν z k,
      coeffS z k (coneBulkCoefficient data β ν x) =
      coeffS z k (coneBulkCoefficient data β ν y)) → x = y)
    (ht : LinearIndependent ℂ bT) (hx : LinearIndependent ℂ bX) (hz : LinearIndependent ℂ bZ)
    (Ψ : Module.End (coneBulkCompletedAlgebra data)
      (IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data))
    (hΨ : ∀ i, Ψ (mT i) = mB i)
    (inp out : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (w : ℤ) (f : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) (u : L × ℤ → (J →₀ ℕ) → Polynomial H[X])
    (h : Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial H[C])
    (hc : LaurentFourierComparison maps (fun l => sub l.1) {l | l.1 ∈ Set.range val}
      (fun l => wt l.1 + l.2 * du) θ w f u h)
    (hf : ∀ β ν z k, (f (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (inp j)) • bT j)
    (hu : ∀ β ν z k, (u (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (out (.inl j))) • bX j)
    (hh : ∀ c β ν z k, (h c (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (out (.inr (c, j)))) • bZ j) :
    Ψ inp = out := by
  classical
  have hc₀ := exists_frame_coordinates maps Ct wt θ sub degT t hscalar hframe
  obtain ⟨y, _, hyT, hyX, hyZ, _⟩ := exists_coordinates_of_comparison data coeffS hS hbd
    val hval hvadd e θ hθ E hE sgn hsgn wt hwt du hdu hreal Ct sub hsub hsubC hsubwt
    chamber hchamber chamberDegree Xt X C maps bT degT bX bZ t mT mB hT hX hZ hc₀ w f u h hc
  have read {I W : Type} [Fintype I] [AddCommGroup W] [Module ℂ W] (b : I → W)
      (hb : LinearIndependent ℂ b) (x y : I → coneBulkCompletedAlgebra data)
      (he : ∀ β ν z k,
        sgn ν • (∑ j, coeffS z k (coneBulkCoefficient data β ν (x j)) • b j) =
        sgn ν • (∑ j, coeffS z k (coneBulkCoefficient data β ν (y j)) • b j)) :
      ∀ i, x i = y i := by
    intro i
    apply hext
    intro β ν z k
    have hsign : sgn ν * sgn ν = 1 := by
      rw [hsgn]
      exact QRR.bulkKoszulSign_mul_self θ _
    have eq := congrArg (fun a : W => sgn ν • a) (he β ν z k)
    simp only [← mul_smul, hsign, one_smul] at eq
    apply sub_eq_zero.mp
    refine Fintype.linearIndependent_iff.mp hb
      (fun j => coeffS z k (coneBulkCoefficient data β ν (x j)) -
        coeffS z k (coneBulkCoefficient data β ν (y j))) ?_ i
    simp only [sub_smul, Finset.sum_sub_distrib, eq, sub_self]
  have hi : inp = ∑ i, y i • mT i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact read bT ht inp (fun j => ∑ i, y i * mT i j)
      (fun β ν z k => (hf β ν z k).symm.trans (hyT β ν z k)) j
  rw [hi, map_sum]
  simp only [map_smul, hΨ]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases j with j | ⟨c, j⟩
  · exact read bX hx (fun j => ∑ i, y i * mB i (.inl j)) (fun j => out (.inl j))
      (fun β ν z k => (hyX β ν z k).symm.trans (hu β ν z k)) j
  · exact read bZ hz (fun j => ∑ i, y i * mB i (.inr (c, j))) (fun j => out (.inr (c, j)))
      (fun β ν z k => (hyZ c β ν z k).symm.trans (hh c β ν z k)) j

end HodgeAtoms
