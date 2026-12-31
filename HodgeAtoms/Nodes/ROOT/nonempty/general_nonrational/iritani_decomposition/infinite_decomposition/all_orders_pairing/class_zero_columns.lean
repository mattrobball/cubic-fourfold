module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.column_homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.BlowupCoefficientRings

set_option autoImplicit false

/-- A family on the chamber whose values at the multiples of the exponent of `q` are `b` at `0`
and zero elsewhere has, after the substitution of coordinates of the blowup, the value `b` at the
zero curve class and zeroth power of the Laurent variable, and zero at all its other powers. -/
theorem blowup_reindex_class_zero {A N B : Type} [AddCommGroup A] [AddCommMonoid B] {s : ℕ}
    (hs : s ≠ 0) {v a : (A × (Fin 3 → ℤ)) × ℤ → N → B} {m : N} {b : B}
    (hsupp : ∀ l, v l m ≠ 0 → l.2 = 0)
    (hv : ∀ k : ℤ, v (k • qExponent A, 0) m = if k = 0 then b else 0)
    (ha : FourierCoefficientReindex (fun l : (A × (Fin 3 → ℤ)) × ℤ =>
      ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1)) v a)
    (k : ℤ) : a (0, k) m = if k = 0 then b else 0 := by
  classical
  have hs' : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hs
  have hfib : ∀ l : (A × (Fin 3 → ℤ)) × ℤ,
      ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1) =
        ((0 : A × (Fin 3 → ℤ)), k) → l.1 = (-l.1.2 2) • qExponent A ∧ (s : ℤ) * l.1.2 2 = k := by
    rintro ⟨⟨n, u⟩, e⟩ h
    have h1 := congrArg Prod.fst h
    have h2 : (s : ℤ) * u 2 = k := congrArg Prod.snd h
    have hn : n = 0 := congrArg Prod.fst h1
    have h0 : u 0 = 0 := congrFun (congrArg Prod.snd h1) 0
    have h3 : u 1 + u 2 = 0 := congrFun (congrArg Prod.snd h1) 1
    refine ⟨Prod.ext ?_ ?_, h2⟩
    · simp [qExponent, hn]
    · funext i
      fin_cases i
      · simp [qExponent, h0]
      · simp [qExponent]
        omega
      · simp [qExponent]
  have hval : ∀ l : (A × (Fin 3 → ℤ)) × ℤ,
      ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1) =
        ((0 : A × (Fin 3 → ℤ)), k) → v l m ≠ 0 → l = 0 ∧ k = 0 := by
    intro l h hne
    obtain ⟨h1, h2⟩ := hfib l h
    have h3 := hsupp l hne
    have h4 : l = ((-l.1.2 2) • qExponent A, 0) := Prod.ext h1 h3
    rw [h4, hv] at hne
    have h5 : -l.1.2 2 = 0 := by
      by_contra hc
      exact hne (ite_eq_right hc)
    refine ⟨?_, ?_⟩
    · rw [h4, h5, zero_smul]
      rfl
    · rw [← h2, neg_eq_zero.1 h5, mul_zero]
  by_cases hk : k = 0
  · subst hk
    have h0 : v 0 m = b := by
      have h := hv 0
      rw [zero_smul, ite_eq_left rfl] at h
      exact h
    rw [ite_eq_left rfl, fourierCoefficientReindex_eq_fibreSum ha,
      fibreSum_eq_single (x := (0 : (A × (Fin 3 → ℤ)) × ℤ)) _ _
        (Prod.ext (map_zero _) (map_zero _)) fun l hl hne => (hval l hl hne).1]
    exact h0
  · rw [ite_eq_right hk]
    refine fourierCoefficientReindex_eq_zero ha _ _ fun l h => ?_
    by_contra hne
    exact hk (hval l h hne).2

/-- The coefficients at the zero curve class and zero bulk monomial of a column of the blowup
projection, read after the substitution of the chamber variables. -/
theorem chamber_column_class_zero {A N H : Type} [AddCommGroup A] [Ring H]
    {s : ℕ} (hs : s ≠ 0) {C : Set (A × (Fin 3 → ℤ))}
    {v : (A × (Fin 3 → ℤ)) × ℤ → N → Polynomial H} {m : N} {b : H}
    (hsupp : ∀ l n, v l n ≠ 0 → l.1 ∈ C ∧ l.2 = 0)
    (hv : ∀ k : ℤ, v (k • qExponent A, 0) m = if k = 0 then Polynomial.C b else 0)
    {g : ℕ → ℤ → H}
    (hg : ∀ a, FourierCoefficientReindex (fun l : (A × (Fin 3 → ℤ)) × ℤ =>
        ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1)) v a →
      ∀ z k, (a (0, k) m).coeff z = g z k) (z : ℕ) (k : ℤ) :
    g z k = if z = 0 ∧ k = 0 then b else 0 := by
  obtain ⟨a, ha, -⟩ := exists_reindex_of_chamber C
    (fun l => ((blowupSubstitutionCoordinates A s).1 l, (blowupSubstitutionCoordinates A s).2 l))
    (blowupSubstitutionCoordinates_injective A s hs) v hsupp
  rw [← hg a ha z k, blowup_reindex_class_zero hs (fun l h => (hsupp l m h).2) hv ha]
  by_cases hk : k = 0
  · by_cases hz : z = 0
    · simp [hk, hz]
    · simp [hk, hz, Polynomial.coeff_C]
  · simp [hk]

/-- A matrix over a completed ring whose columns, read in a linearly independent family of
classes at the zero curve class and zero bulk monomial, are the classes themselves, reduces to
the identity matrix. -/
theorem reduce_eq_one_of_columns {K R T H : Type} [Fintype K] [DecidableEq K] [CommRing R]
    [Algebra ℂ R] [Ring T] [AddCommGroup H] [Module ℂ H] (π : T →+* R)
    (coeffS : ℕ → ℤ → R →ₗ[ℂ] ℂ) (hsep : ∀ x y : R, (∀ z k, coeffS z k x = coeffS z k y) → x = y)
    (hone : ∀ z k, coeffS z k 1 = if z = 0 ∧ k = 0 then 1 else 0)
    {bT : K → H} (hli : LinearIndependent ℂ bT) (A : Module.End T (K → T))
    (h : ∀ j z k, ∑ i, coeffS z k (π (A (Pi.basisFun T K j) i)) • bT i =
      if z = 0 ∧ k = 0 then bT j else 0) :
    (Pi.basisFun R K).constr R (fun j i => π (A (Pi.basisFun T K j) i)) =
      (1 : Module.End R (K → R)) := by
  refine (Pi.basisFun R K).ext fun j => ?_
  rw [Module.Basis.constr_basis, Module.End.one_apply]
  funext i
  refine hsep _ _ fun z k => ?_
  have h1 : ∑ i, (coeffS z k (π (A (Pi.basisFun T K j) i)) -
      coeffS z k (Pi.basisFun R K j i)) • bT i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h j z k, sub_eq_zero]
    have h2 : ∀ i, coeffS z k (Pi.basisFun R K j i) • bT i =
        if i = j then (if z = 0 ∧ k = 0 then bT j else 0) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Pi.basisFun_apply, Pi.single_eq_same, hone]
        split_ifs
        · exact one_smul _ _
        · exact zero_smul _ _
      · rw [ite_eq_right hij, Pi.basisFun_apply, Pi.single_eq_of_ne hij, map_zero, zero_smul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ _)]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h1 i)

end HodgeAtoms
