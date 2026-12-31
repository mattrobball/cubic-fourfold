module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.comparison_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.chamber_laurent
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ


local notation "Lat[" N "]" => (N × (Fin 3 → ℤ))

/-- Read the three signed matrices as vector-valued Laurent coefficients. -/
theorem finiteSlice_integral_frame_readings
    {N J M R : Type} [AddCommGroup N] [LinearOrder J]
    (s : ℕ) (hs : s ≠ 0) (Ct D : Set Lat[N])
    (val : M → Lat[N]) (hval : ∀ β, val β ∈ D)
    (hsub : ∀ x ∈ Ct, (blowupSubstitutionCoordinates N s).1 x ∈ D)
    (hD : ∀ x ∈ D, x.2 2 = 0) (wt : Lat[N] → ℤ) {du : ℤ} (hdu : du < 0)
    (hw : ∀ x, wt ((blowupSubstitutionCoordinates N s).1 x) +
      (blowupSubstitutionCoordinates N s).2 x * du = wt x)
    {d : {a : ℕ // 0 < a} → ℕ} (θ : J → ℤ)
    (E : Idx[d] → J →₀ ℕ) (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν * sgn ν = 1)
    (read : M → Idx[d] → ℕ → ℤ → R → ℂ)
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
    (mT mB : IX ⊕ (Fin (r - 1) × IZ) → IX ⊕ (Fin (r - 1) × IZ) → R)
    (ht : ∀ i j β ν z k, read β ν z k (mT i j) = sgn ν • bT.repr
      ((if (s : ℤ) ∣ k then (maps.blowup (degT i) (t i)).val
        (((val β).1, ![(val β).2 0, (val β).2 1 - k / s, k / s]), 0) (E ν)
        else 0).coeff z) j)
    (hx : ∀ i j β ν z k, read β ν z k (mB i (.inl j)) = sgn ν • bX.repr
      (((maps.base (degT i) (t i)).val (val β, k) (E ν)).coeff z) j)
    (hz : ∀ i c j β ν z k, read β ν z k (mB i (.inr (c, j))) = sgn ν • bZ.repr
      (((maps.center c (degT i) (t i)).val (val β, k) (E ν)).coeff z) j) :
    (∀ i, ∀ a : Lat[N] × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : Lat[N] × ℤ => ((blowupSubstitutionCoordinates N s).1 l.1, (blowupSubstitutionCoordinates N s).2 l.1)) (maps.blowup (degT i : ℤ) (t i)).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, read β ν z k (mT i j) • bT j)
    ∧ (∀ i β ν z k, ((maps.base (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, read β ν z k (mB i (.inl j)) • bX j)
    ∧ (∀ i c β ν z k, ((maps.center c (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, read β ν z k (mB i (.inr (c, j))) • bZ j) := by
  have recover {W I : Type} [AddCommGroup W] [Module ℂ W] [Fintype I]
      (b : Module.Basis I ℂ W) (ν : Idx[d]) (y : W) (p : I → ℂ)
      (hp : ∀ j, p j = sgn ν • b.repr y j) : y = sgn ν • ∑ j, p j • b j := by
    have he : ∑ j, p j • b j = sgn ν • y := by
      conv_rhs => rw [← b.sum_repr y]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp, smul_assoc]
    rw [he, smul_smul, hsgn, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro i a ha β ν z k
    obtain ⟨a', ha', hc⟩ := exists_laurentPiece_of_chamberPiece s hs Ct D hsub hD wt hdu hw θ _
      (maps.blowup (degT i) (t i))
    rw [fourierCoefficientReindex_unique ha ha', hc _ (hval β)]
    exact recover bT ν _ _ (fun j => ht i j β ν z k)
  · intro i β ν z k
    exact recover bX ν _ _ (fun j => hx i j β ν z k)
  · intro i c β ν z k
    exact recover bZ ν _ _ (fun j => hz i c j β ν z k)

end HodgeAtoms
