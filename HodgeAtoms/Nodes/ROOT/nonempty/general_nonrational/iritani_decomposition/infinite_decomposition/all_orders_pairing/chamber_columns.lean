module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Group.Submonoid.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support

/-!
The support of the coefficient families of the three projections: the reindexing of a chamber
family by the substitution of the exceptional variable, and the sum decompositions of curve
classes.
-/

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms.BlowupCoefficientRings

/-- A monoid with an additive energy in the natural numbers, all of whose sublevel sets are
finite, has finitely many decompositions of each element as a sum of two. -/
theorem nonempty_hasAntidiagonal_of_energy {M : Type} [AddCommMonoid M] (energy : M →+ ℕ)
    (hfin : ∀ b : ℕ, {β : M | energy β < b}.Finite) : Nonempty (Finset.HasAntidiagonal M) := by
  classical
  have hF : ∀ c : M, {p : M × M | p.1 + p.2 = c}.Finite := by
    intro c
    refine ((hfin (energy c + 1)).prod (hfin (energy c + 1))).subset ?_
    rintro ⟨x, y⟩ hxy
    have h : energy x + energy y = energy c := by
      rw [← map_add]
      exact congrArg energy hxy
    exact ⟨by simp only [Set.mem_setOf_eq]; omega, by simp only [Set.mem_setOf_eq]; omega⟩
  exact ⟨{ antidiagonal := fun c => (hF c).toFinset
           mem_antidiagonal := fun {c p} => by simp }⟩

/-- The substitution of the exceptional variable sends the lattice elements of the blowup chamber
to the common curve monoid. -/
theorem blowupSubstitutionCoordinates_mem {A : Type} [AddCommGroup A] (s : ℕ)
    {QW Ct : AddSubmonoid (A × (Fin 3 → ℤ))} (hQ0 : ∀ d ∈ QW, d.2 2 = 0)
    (hy : (((0, ![0, 0, 1]) + (0, ![0, 1, -1])) : A × (Fin 3 → ℤ)) ∈ QW)
    (hdec : ∀ l ∈ Ct, ∃ d ∈ QW, ∃ i j : ℕ,
      l = d + (i • ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ)) + j • (0, ![0, 1, -1]))) :
    ∀ l ∈ Ct, (blowupSubstitutionCoordinates A s).1 l ∈ QW := by
  intro l hl
  obtain ⟨d, hd, i, j, rfl⟩ := hdec l hl
  have h1 : (blowupSubstitutionCoordinates A s).1 d = d := by
    refine Prod.ext rfl ?_
    funext t
    fin_cases t
    · rfl
    · change d.2 1 + d.2 2 = d.2 1
      rw [hQ0 d hd, add_zero]
    · change (0 : ℤ) = d.2 2
      rw [hQ0 d hd]
  have h2 : (blowupSubstitutionCoordinates A s).1 (0, ![0, 0, 1]) =
      ((0, ![0, 0, 1]) + (0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) := by
    refine Prod.ext (by simp [blowupSubstitutionCoordinates]) ?_
    funext t
    fin_cases t <;> simp [blowupSubstitutionCoordinates]
  have h3 : (blowupSubstitutionCoordinates A s).1 ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) = 0 := by
    refine Prod.ext rfl ?_
    funext t
    fin_cases t <;> simp [blowupSubstitutionCoordinates]
  rw [map_add, map_add, map_nsmul, map_nsmul, h1, h2, h3, smul_zero, add_zero]
  exact QW.add_mem hd (QW.nsmul_mem hy i)

/-- The degree of the ramified exceptional variable is negative. -/
theorem exceptionalVariableDegree_neg (r : ℤ) : (if Even r then (-2 : ℤ) else -1) < 0 := by
  split_ifs <;> norm_num

/-- The ramification index is not zero. -/
theorem ramificationIndex_ne_zero (r : ℤ) (hr : 2 ≤ r) : ramificationIndex r hr ≠ 0 := by
  intro h0
  exact (frameApprox_stride_eq hr).2.1 (by rw [h0]; simp)

/-- A coefficient family supported on the chamber, where the substitution is injective, can be
reindexed, and the result is supported on the image of the support. -/
theorem exists_reindex_of_chamber {L N A : Type} [AddCommMonoid A] (C : Set L)
    (sub : L → L × ℤ) (hinj : Function.Injective sub) (v : L × ℤ → N → A)
    (hv : ∀ l m, v l m ≠ 0 → l.1 ∈ C ∧ l.2 = 0) :
    ∃ a : L × ℤ → N → A, FourierCoefficientReindex (fun l : L × ℤ => sub l.1) v a ∧
      ∀ l m, a l m ≠ 0 → ∃ x ∈ C, sub x = l ∧ v (x, 0) m ≠ 0 := by
  obtain ⟨a, ha⟩ := fourierCoefficientReindex_exists_of_fibre_finite
    (exponent := fun l : L × ℤ => sub l.1) (v := v) (by
      intro l m
      refine Set.Subsingleton.finite ?_
      rintro ⟨x, i⟩ ⟨hx, hx0⟩ ⟨y, j⟩ ⟨hy, hy0⟩
      have hxy : x = y := hinj (hx.trans hy.symm)
      exact Prod.ext hxy ((hv _ _ hx0).2.trans (hv _ _ hy0).2.symm))
  refine ⟨a, ha, fun l m hne => ?_⟩
  obtain ⟨⟨x, i⟩, hx, hx0⟩ := frameApprox_exists_of_reindex_ne_zero ha hne
  obtain ⟨hC, hi⟩ := hv _ _ hx0
  have hi' : i = 0 := hi
  subst hi'
  exact ⟨x, hC, hx, hx0⟩

/-- A member of a positive loop module is supported on the allowed lattice elements and on the
monomials whose odd exponents are at most one. -/
theorem support_of_mem_fourierTargetPositivePiece {F L J : Type} [TopologicalSpace F]
    {allowed : L × ℤ → Prop} {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (hv : v ∈ fourierTargetPositivePiece F L J allowed weight bulk w) (l : L × ℤ) (m : J →₀ ℕ)
    (hne : v l m ≠ 0) : allowed l ∧ ∀ j, Odd (bulk j) → m j ≤ 1 := by
  have h := (mem_fourierTargetPositivePiece_iff.1 hv).1 l m
  by_contra hcon
  refine hne (h ?_)
  by_cases ha : allowed l
  · right
    by_contra h2
    push Not at h2
    exact hcon ⟨ha, h2⟩
  · exact Or.inl ha

end HodgeAtoms.BlowupCoefficientRings
