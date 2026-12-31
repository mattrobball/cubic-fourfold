module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_quotient
public import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Deformation.FinitePresentation

public section
open HodgeAtoms.extendedReesAlgebra
namespace HodgeAtoms.Stack

/-- On a deformation chart the ideal of a flat closure is determined
by its restriction off zero. Its special ideal is the kernel of the
map to the associated graded of the restricted centre. -/
theorem regularSpecialization_specialIdeal {R A : Type} [CommRing R] [CommRing A]
    (J : Ideal R) (K : Ideal A) (f : R →+* A) (hf : Function.Surjective f)
    (e : J.map f = K) (h : J ≤ K.comap f) :
    let B := extendedReesAlgebra J
    let t := param J
    let Q := (RingHom.ker f).map (algebraMap R B)
    ∀ (L : Ideal B) (S : Type) [CommRing S] [Algebra B S] [IsLocalization.Away t S],
      (∀ x : B, t * x ∈ L → x ∈ L) →
      L.map (algebraMap B S) = Q.map (algebraMap B S) →
      L = RingHom.ker (extendedReesAlgebra.map f e.le) ∧
        L.map (symbol J).toRingHom = RingHom.ker (Ideal.AssociatedGraded.map f h) := by
  intro B t Q L S _ _ _ reg loc
  let p := extendedReesAlgebra.map f e.le
  obtain ⟨surj, ker, sym⟩ := regularSpecialization_reesQuotient J K f hf e
  have hl : L = RingHom.ker p := by
    rw [ker]
    have sat (x : B) (n : ℕ) (hx : t ^ n * x ∈ L) : x ∈ L := by
      induction n with
      | zero => simpa using hx
      | succ n ih => apply ih; apply reg; rwa [pow_succ', mul_assoc] at hx
    have ha := IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) S
    apply le_antisymm
    · intro x hx
      have hy := Ideal.mem_map_of_mem (algebraMap B S) hx
      rw [loc, ha] at hy
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hy
      apply le_iSup (fun i : ℕ => Q.colon {t ^ i}) n
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    · apply iSup_le
      intro n x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hx
      have hy : algebraMap B S (t ^ n * x) ∈ Q.map (algebraMap B S) :=
        Ideal.mem_map_of_mem _ hx
      rw [← loc, ha] at hy
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hy
      exact sat x n (sat _ m hm)
  refine ⟨hl, ?_⟩
  rw [hl]
  have ht : p (param J) = param K := by
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f (param J).val = (param K).val
    rw [param_coe, param_coe]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
  refine @Stacks.Ideal.map_ker_eq_ker_of_comp_eq B J.AssociatedGraded
    (extendedReesAlgebra K) K.AssociatedGraded _ _ _ _ p (symbol J).toRingHom
    (symbol K).toRingHom (Ideal.AssociatedGraded.map f h) ?_ surj ?_ ?_
  · exact RingHom.ext (fun x => sym h x)
  · exact symbol_surjective J
  change RingHom.ker (symbol K) = (RingHom.ker (symbol J)).map p
  rw [symbol_ker K _ (param_coe K), symbol_ker J _ (param_coe J), Ideal.map_span,
    Set.image_singleton, ht]

end HodgeAtoms.Stack
