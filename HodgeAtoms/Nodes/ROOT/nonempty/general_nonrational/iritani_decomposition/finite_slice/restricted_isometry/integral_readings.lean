module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.integral_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.frame_readings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.realize_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ


local notation "Lat[" N "]" => (N × (Fin 3 → ℤ))

/-- A Laurent comparison read in a signed integral frame is the graph of the
base and center matrix composed with the inverse blowup matrix. -/
theorem finiteSlice_integral_comparison_of_readings
    {N J M : Type} [AddCommGroup N] [LinearOrder J] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wtM : M →+ ℝ} (hfin : ∀ B : ℝ, {β | wtM β < B}.Finite)
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wtM d)
    (s : ℕ) (hs : s ≠ 0) (Ct D : Set Lat[N])
    (val : M → Lat[N]) (hval : Function.Injective val) (hvadd : ∀ x y, val (x + y) = val x + val y)
    (hDval : D = Set.range val)
    (hsub : ∀ x ∈ Ct, (blowupSubstitutionCoordinates N s).1 x ∈ D)
    (hD : ∀ x ∈ D, x.2 2 = 0) (wt : Lat[N] → ℤ)
    (hw : ∀ x, wt ((blowupSubstitutionCoordinates N s).1 x) +
      (blowupSubstitutionCoordinates N s).2 x * du = wt x)
    (hwt : ∀ β, wt (val β) = degM β)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (Xt X C : SmoothProjectiveComplexVariety) {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Lat[N] J (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) Lat[N] J (fun l => l.1 ∈ D)
        (fun l => wt l.1 + l.2 * du) θ)
      (fourierTargetPositivePiece (ComplexPoint C.over) Lat[N] J (fun l => l.1 ∈ D)
        (fun l => wt l.1 + l.2 * du) θ) r)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) ℂ H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : Module.Basis IX ℂ H[X]) (bZ : Module.Basis IZ ℂ H[C])
    (t : ∀ i : IX ⊕ (Fin (r - 1) × IZ), (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (degT i : ℤ)) (G.2.1 (degT i : ℤ)) (G.2.2 (degT i : ℤ))).lim)
    :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (A Φ : Module.End (coneBulkCompletedAlgebra data)
      (IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)) (_hA : IsUnit A),
    let read := fun β ν z k x => laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
    let mT := fun i => A (Pi.basisFun _ _ i)
    let mB := fun i => Φ (Pi.basisFun _ _ i)
    let sub := (blowupSubstitutionCoordinates N s).1.prod (blowupSubstitutionCoordinates N s).2
    ∀ (_ht : ∀ i j β ν z k, read β ν z k (mT i j) = sgn ν • bT.repr
      ((if (s : ℤ) ∣ k then (maps.blowup (degT i) (t i)).val
        (((val β).1, ![(val β).2 0, (val β).2 1 - k / s, k / s]), 0) (E ν)
        else 0).coeff z) j)
    (_hx : ∀ i j β ν z k, read β ν z k (mB i (.inl j)) = sgn ν • bX.repr
      (((maps.base (degT i) (t i)).val (val β, k) (E ν)).coeff z) j)
    (_hz : ∀ i c j β ν z k, read β ν z k (mB i (.inr (c, j))) = sgn ν • bZ.repr
      (((maps.center c (degT i) (t i)).val (val β, k) (E ν)).coeff z) j)
    (_hscalar : ∀ (u : ℤ) (c : Lat[N] → (J →₀ ℕ) → Polynomial ℂ), FourierChamberScalarWeight Ct wt θ u c →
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
    (_hframe : ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
        (G.2.2 w)).lim),
      ∃ c : (IX ⊕ (Fin (r - 1) × IZ)) → Lat[N] → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight Ct wt θ (w - degT i) (c i)) ∧
        ∃ value : (IX ⊕ (Fin (r - 1) × IZ)) → (Lat[N] × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
          (∀ i, ∃ scalar, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) θ scalar
              (maps.blowup (degT i) (t i)).val (value i)) ∧
          (maps.blowup w x).val = ∑ i, value i)
    (inp out : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (w : ℤ) (f : Lat[N] × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) (u : Lat[N] × ℤ → (J →₀ ℕ) → Polynomial H[X])
    (h : Fin (r - 1) → Lat[N] × ℤ → (J →₀ ℕ) → Polynomial H[C])
    (_hc : LaurentFourierComparison maps (fun l => sub l.1) {l | l.1 ∈ D}
      (fun l => wt l.1 + l.2 * du) θ w f u h)
    (_hf : ∀ β ν z k, (f (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (inp j)) • bT j)
    (_hu : ∀ β ν z k, (u (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (out (.inl j))) • bX j)
    (_hh : ∀ c β ν z k, (h c (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (out (.inr (c, j)))) • bZ j),
    (Φ * Ring.inverse A) inp = out := by
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro A Φ hA read mT mB sub ht hx hz hscalar hframe inp out w f u h hc hf hu hh
  subst D
  have hsign : ∀ ν, sgn ν * sgn ν = 1 := by
    intro ν
    rw [hsgn]
    exact QRR.bulkKoszulSign_mul_self θ _
  have hv := finiteSlice_integral_frame_readings s hs Ct (Set.range val) val
    (fun β => ⟨β, rfl⟩) hsub hD wt hdu hw θ E sgn hsign read
    Xt X C maps bT degT bX bZ t mT mB ht hx hz
  have hΨ : ∀ i, (Φ * Ring.inverse A) (mT i) = mB i := by
    intro i
    change (Φ * Ring.inverse A * A) (Pi.basisFun _ _ i) = _
    rw [mul_assoc, Ring.inverse_mul_cancel A hA, mul_one]
  exact finiteSlice_comparison_of_frame_readings data laur.presentation.coefficient
    (laurentCoefficient_mul du laur) (fun x => (laurentCoefficient_support du hdu laur x).1)
    val hval hvadd e θ hθ E hE sgn hsgn wt hwt du hdu
    (finiteSlice_realize_homogeneous_coefficients hdu laur hfin e θ hθ E hE data)
    Ct sub (blowupSubstitutionCoordinates_injective N s hs) hsub hw
    (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun _ => Iff.rfl) (fun l => wt l.1)
    Xt X C maps bT degT bX bZ t mT mB hv.1 hv.2.1 hv.2.2 hscalar hframe
    (coneBulk_eq_of_laurentCoefficient laur data) bT.linearIndependent bX.linearIndependent
    bZ.linearIndependent _ hΨ inp out w f u h hc hf hu hh

end HodgeAtoms
