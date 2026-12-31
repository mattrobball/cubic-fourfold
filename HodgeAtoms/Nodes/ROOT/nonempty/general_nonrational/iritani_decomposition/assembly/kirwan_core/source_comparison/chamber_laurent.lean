module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.realization
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum

/-!
An element of the Fourier target of the blowup chamber, written in the common variables of the three
targets.
-/

public section

open scoped DirectSum BigOperators
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

/-- The substitution of the exceptional variable sends an element of the positive Fourier target of
the blowup chamber to an element of the positive Laurent target of the same weight, and the
coefficient at `(β, k)` is that of the only chamber exponent over it. -/
theorem exists_laurentPiece_of_chamberPiece {A F J : Type} [AddCommGroup A] [TopologicalSpace F]
    (s : ℕ) (hs : s ≠ 0) (C D : Set (A × (Fin 3 → ℤ)))
    (hsub : ∀ x ∈ C, (blowupSubstitutionCoordinates A s).1 x ∈ D) (hD : ∀ x ∈ D, x.2 2 = 0)
    (wt : A × (Fin 3 → ℤ) → ℤ) {du : ℤ} (hdu : du < 0)
    (hwt : ∀ x, wt ((blowupSubstitutionCoordinates A s).1 x) +
      (blowupSubstitutionCoordinates A s).2 x * du = wt x) (θ : J → ℤ) (w : ℤ)
    (v : fourierTargetPositivePiece F (A × (Fin 3 → ℤ)) J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => wt l.1) θ w) :
    ∃ a : fourierTargetPositivePiece F (A × (Fin 3 → ℤ)) J (fun l => l.1 ∈ D)
        (fun l => wt l.1 + l.2 * du) θ w,
      FourierCoefficientReindex (fun l : (A × (Fin 3 → ℤ)) × ℤ =>
        ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1))
        v.val a.val ∧
      ∀ β ∈ D, ∀ (k : ℤ) m, a.val (β, k) m =
        if (s : ℤ) ∣ k then v.val ((β.1, ![β.2 0, β.2 1 - k / s, k / s]), 0) m else 0 := by
  classical
  let sub : A × (Fin 3 → ℤ) → (A × (Fin 3 → ℤ)) × ℤ := fun x =>
    ((blowupSubstitutionCoordinates A s).1 x, (blowupSubstitutionCoordinates A s).2 x)
  have hinj : Function.Injective sub := blowupSubstitutionCoordinates_injective A s hs
  have hs' : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs
  obtain ⟨h0, -, hw⟩ := mem_fourierTargetPositivePiece_iff.mp v.2
  have hv : ∀ l m, v.val l m ≠ 0 → l.1 ∈ C ∧ l.2 = 0 := by
    intro l m hne
    by_contra hn
    exact hne (h0 l m (Or.inl hn))
  obtain ⟨a, ha, hasupp⟩ := exists_reindex_of_chamber C sub hinj v.val hv
  have hval : ∀ x m, a (sub x) m = v.val (x, 0) m := by
    intro x m
    rw [fourierCoefficientReindex_eq_fibreSum ha, SourceMapInjective.fibreSum]
    refine (finsum_eq_single _ (x, (0 : ℤ)) ?_).trans ?_
    · rintro ⟨y, i⟩ hne
      rw [finsum_eq_if]
      split_ifs with hy
      · by_contra hz
        have h1 := (hv _ _ hz).2
        have h2 : y = x := hinj hy
        exact hne (Prod.ext h2 h1)
      · rfl
    · exact (finsum_eq_if).trans (if_pos rfl)
  obtain ⟨a', ha'⟩ := exists_fourierTargetPositivePiece_coeff (F := F) (fun l => l.1 ∈ D) wt du hdu θ w
    (fun l m z => (a l m).coeff z) (by
      intro l m z h
      by_contra hne
      have hne' : a l m ≠ 0 := fun h' => hne (by rw [h', Polynomial.coeff_zero])
      obtain ⟨x, hx, rfl, hvx⟩ := hasupp l m hne'
      rcases h with h | h
      · exact h (hsub x hx)
      · exact hvx (h0 _ _ (Or.inr h))) (by
      intro l m z n hne
      have hne' : a l m ≠ 0 := fun h' => hne (by rw [h', Polynomial.coeff_zero]; rfl)
      obtain ⟨x, hx, rfl, hvx⟩ := hasupp l m hne'
      rw [hval] at hne
      have h1 := hw _ _ _ _ hne
      have h2 := hwt x
      simp only [sub] at h1 ⊢
      omega)
  have haa : a'.val = a := by
    funext l m
    exact Polynomial.ext fun z => ha' l m z
  refine ⟨a', by rw [haa]; exact ha, fun β hβ k m => ?_⟩
  rw [haa]
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    have hq : (s : ℤ) * q / s = q := Int.mul_ediv_cancel_left q hs'
    rw [hq, ← hval]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [sub, (blowupSubstitutionCoordinates_apply A s _).1]
    · simp only [sub, (blowupSubstitutionCoordinates_apply A s _).1]
      funext i
      fin_cases i
      · simp
      · simp
      · simpa using hD β hβ
    · simp only [sub, (blowupSubstitutionCoordinates_apply A s _).2]
      simp
  · by_contra hne
    obtain ⟨x, -, hx, -⟩ := hasupp _ _ hne
    apply hk
    have h1 : (blowupSubstitutionCoordinates A s).2 x = k := congrArg Prod.snd hx
    rw [← h1, (blowupSubstitutionCoordinates_apply A s x).2]
    exact Dvd.intro _ rfl

end HodgeAtoms
