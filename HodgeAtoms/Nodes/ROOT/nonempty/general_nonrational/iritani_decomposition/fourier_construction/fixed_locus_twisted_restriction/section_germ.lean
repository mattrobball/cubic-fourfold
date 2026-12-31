module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_germ
public section
open IsLocalRing
namespace HodgeAtoms

/-- A tame periodic symmetry fixing a principal divisor and becoming
trivial in a ring where the divisor equation survives is trivial on
the local ring. -/
theorem bigJFixed_section_germ {R A : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] (f : R →+* R) (q : R →+* A)
    (t : R) (ht : t ∈ maximalIdeal R) (survives : q t ≠ 0)
    (fix : ∀ x, f x - x ∈ Ideal.span {t}) (eq : ∀ x, q (f x) = q x)
    (N : ℕ) (unit : IsUnit (N : R)) (period : ∀ x, f^[N] x = x) :
    f = RingHom.id R := by
  have le : Ideal.span {t} ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  refine bigJFixed_torsion_germ f (fun x => le (fix x)) ?_ N unit period
  intro x _
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (fix x)
  have h : u ∈ maximalIdeal R := by
    intro hunit
    have zero : q t * q u = 0 := by rw [← map_mul,← hu,map_sub,eq,sub_self]
    exact survives (((IsUnit.map q hunit).mul_right_cancel
      (zero.trans (zero_mul _).symm)))
  rw [hu,sq]
  exact Ideal.mul_mem_mul ht h
end HodgeAtoms
