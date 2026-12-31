module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.levels
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.recursion
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.coeffs_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.values
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace HodgeAtoms

/-- Scalar basis expansion in the chamber positive piece: every element of
weight `w` is uniquely a finite combination, over a homogeneous basis of the
cohomology ring, of chamber scalar multiples of fixed lifts of the basis
elements. -/
@[blueprint "fourier_chamber_scalar_basis"]
theorem fourierChamberScalarBasis
    {F : Type} [TopologicalSpace F] {K : ℕ} {L J : Type} [AddCommGroup L]
    [LinearOrder J] {C : AddSubmonoid L} {deg : L →+ ℤ} {theta : J → ℤ} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)} {d : Fin K → ℕ}
    (hbeta : ∀ i n, n ≠ d i → (beta i) n = 0)
    {a : ∀ i, fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => deg l.1) theta ((d i : ℤ))}
    (ha0 : ∀ i, (a i).val (0, 0) 0 = Polynomial.C (beta i))
    {w : ℤ}
    {u : fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => deg l.1) theta w} :
    ∃! c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ,
      (∀ i, FourierChamberScalarWeight (C : Set L) (fun l => deg l) theta
        (w - (d i : ℤ)) (c i)) ∧
      ∃ value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial
          (OrdinaryCohomologyRing F ℂ),
        (∀ i, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
          FourierCoefficientReindex (fun l => (l, 0)) (c i) scalar ∧
          FourierChamberScalarAction theta scalar (a i).val (value i)) ∧
        u.val = ∑ i, value i := by
  classical
  have ha_iff := fun i => (mem_fourierTargetPositivePiece_iff).mp (a i).property
  have hu_iff := (mem_fourierTargetPositivePiece_iff).mp u.property
  have ha_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → (a i).val x m = 0 := by
    intro i x m hx
    obtain ⟨l, k⟩ := x
    apply (ha_iff i).1 (l, k) m
    rcases hx with hk | hl
    · exact Or.inl (fun hallowed => hk hallowed.2)
    · exact Or.inl (fun hallowed => hl hallowed.1)
  have ha_eq : ∀ i l k m kk n, (((a i).val (l, k) m).coeff kk) n ≠ 0 →
      deg l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (kk : ℤ) + (n : ℤ) =
        ((d i : ℕ) : ℤ) :=
    fun i l k m kk n h => (ha_iff i).2.2 (l, k) m kk n h
  have hu_eq : ∀ l k m kk n, ((u.val (l, k) m).coeff kk) n ≠ 0 →
      deg l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (kk : ℤ) + (n : ℤ) = w :=
    fun l k m kk n h => hu_iff.2.2 (l, k) m kk n h
  have hu_supp : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j) →
      u.val x m = 0 := by
    intro x m hx
    obtain ⟨l, k⟩ := x
    apply hu_iff.1 (l, k) m
    rcases hx with hk | hl | hodd
    · exact Or.inl (fun hallowed => hk hallowed.2)
    · exact Or.inl (fun hallowed => hl hallowed.1)
    · exact Or.inr hodd
  obtain ⟨cF, hc_bad, hc_good, hu_decomp⟩ :=
    fourierChamberScalarBasis_exists_coeffs he hfin beta
      (fun i l m => (a i).val (l, 0) m) (fun l m => u.val (l, 0) m)
  have hweightF := fourierChamberScalarBasis_coeffs_weight he hfin hbeta
    (a := fun i l m => (a i).val (l, 0) m) (u := fun l m => u.val (l, 0) m)
    (cF := cF)
    (fun i l m kk n h => ha_eq i l 0 m kk n h)
    (fun l m kk n h => hu_eq l 0 m kk n h)
    hc_bad hc_good
  obtain ⟨scalar, value, hact_re, hsumU⟩ :=
    fourierChamberScalarBasis_values he hfin
      (a := fun i => (a i).val) (U := u.val) (u := fun l m => u.val (l, 0) m)
      (cF := cF) (fun l m => rfl) hu_supp ha_supp ha0 hc_bad hu_decomp
  refine ⟨fun i l m => cF l m i, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [fourierChamberScalarWeight_iff]
    refine ⟨?_, ?_⟩
    · intro l m hlodd
      apply hc_bad l m _ i
      rcases hlodd with hl | ⟨j, hjo, hjm⟩
      · exact Or.inl (fun h => hl (SetLike.mem_coe.mpr h))
      · exact Or.inr ⟨j, hjo, hjm⟩
    · intro l m k hk
      exact hweightF l m i k hk
  · exact ⟨value, fun i => ⟨scalar i, (hact_re i).1, (hact_re i).2⟩, hsumU⟩
  · intro c' hc'
    obtain ⟨hc'w, value', hact', hsum'⟩ := hc'
    choose scalar' hscalar' using hact'
    have hc'_supp : ∀ i l m, l ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j) →
        c' i l m = 0 := by
      intro i l m h
      have hw := (fourierChamberScalarWeight_iff (C : Set L) (fun l => deg l) theta
        (w - ((d i : ℕ) : ℤ)) (c' i)).mp (hc'w i)
      apply hw.1 l m
      rcases h with hl | hodd
      · exact Or.inl (fun hh => hl (SetLike.mem_coe.mp hh))
      · exact Or.inr hodd
    have hfib : ∀ x : L × ℤ, {d : L | (fun l => (l, (0 : ℤ))) d = x}.Finite := by
      intro x
      refine (Set.finite_singleton x.1).subset ?_
      intro d hd
      rw [Set.mem_singleton_iff]
      exact congrArg Prod.fst hd
    have hdiff := fourierChamberScalarBasis_eq_zero_of_level he hfin (∅ : Set L)
      (by simp) beta (fun i => (a i).val)
      (fun i x m h => (ha_iff i).1 x m (Or.inl h))
      (fun i x m h => (ha_iff i).1 x m (Or.inr h))
      ha0
      (fun i l m => c' i l m - cF l m i)
      (by
        intro i l m h
        show c' i l m - cF l m i = 0
        rw [hc'_supp i l m h, hc_bad l m h i, sub_self])
      (fun i x m => scalar' i x m - scalar i x m)
      (fun i => fourierCoefficientReindex_sub hfib (hact_re i).1 (hscalar' i).1)
      (fun i x m => value' i x m - value i x m)
      (fun i => fourierChamberScalarAction_sub_scalar (hact_re i).2 (hscalar' i).2)
      (by
        intro l m _
        show (∑ i, (value' i (l, 0) m - value i (l, 0) m)) = 0
        rw [Finset.sum_sub_distrib]
        have h1 : (∑ i, value' i (l, 0) m) = u.val (l, 0) m := by
          rw [← Finset.sum_apply, ← Finset.sum_apply, ← hsum']
        have h2 : (∑ i, value i (l, 0) m) = u.val (l, 0) m := by
          rw [← Finset.sum_apply, ← Finset.sum_apply, ← hsumU]
        rw [h1, h2, sub_self])
    funext i l m
    exact sub_eq_zero.mp (hdiff i l m (by simp))

end HodgeAtoms
