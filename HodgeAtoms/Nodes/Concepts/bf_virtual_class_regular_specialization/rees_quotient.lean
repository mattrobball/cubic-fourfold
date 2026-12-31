module

public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.saturation_flat
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine

public section
open LaurentPolynomial
namespace HodgeAtoms.Stack

/-- The deformation of a closed subscheme is the parameter saturation
of its inverse image in the deformation of the ambient. On the special
fibre the quotient induces the usual map of associated graded rings. -/
theorem regularSpecialization_reesQuotient {R A : Type} [CommRing R] [CommRing A]
    (J : Ideal R) (K : Ideal A) (f : R →+* A) (hf : Function.Surjective f)
    (e : J.map f = K) :
    let p := extendedReesAlgebra.map f e.le
    Function.Surjective p ∧
      RingHom.ker p = ⨆ i : ℕ,
        ((RingHom.ker f).map (algebraMap R (extendedReesAlgebra J))).colon
          {extendedReesAlgebra.param J ^ i} ∧
      ∀ h : J ≤ K.comap f, ∀ x,
        extendedReesAlgebra.symbol K (p x) =
          Ideal.AssociatedGraded.map f h (extendedReesAlgebra.symbol J x) := by
  classical
  intro p
  have hc (x : extendedReesAlgebra J) (n : ℤ) : (p x).val.coeff n = f (x.val.coeff n) := by
    change (AddMonoidAlgebra.mapRingHom ℤ f x.val).coeff n = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
  refine ⟨?_, ?_, fun h x => extendedReesAlgebra.symbol_natural J K f h x (p x) (fun _ => hc x _)⟩
  · intro y
    have lift (n : ℤ) : ∃ z : R, z ∈ J ^ (-n).toNat ∧ f z = y.val.coeff n ∧
        (z ≠ 0 → n ∈ y.val.coeff.support) := by
      by_cases hy : y.val.coeff n = 0
      · exact ⟨0, Ideal.zero_mem _, (map_zero f).trans hy.symm, fun h => (h rfl).elim⟩
      have hm : y.val.coeff n ∈ (J ^ (-n).toNat).map f := by
        rw [Ideal.map_pow, e]
        exact y.property n
      obtain ⟨z, hz, h⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hm
      exact ⟨z, hz, h, fun _ => Finsupp.mem_support_iff.mpr hy⟩
    choose z hz he hs using lift
    let v : LaurentPolynomial R := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset y.val.coeff.support z hs)
    let x : extendedReesAlgebra J := ⟨v, fun n => hz n⟩
    refine ⟨x, Subtype.ext ?_⟩
    ext n
    exact (hc x n).trans (he n)
  · ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      refine mem_saturation_of_coeff_mem J (RingHom.ker f) x fun n => ?_
      rw [RingHom.mem_ker, ← hc, hx]
      rfl
    · intro hx
      apply Subtype.ext
      ext n
      exact (hc x n).trans (RingHom.mem_ker.mp (coeff_mem_of_mem_saturation J (RingHom.ker f) n hx))

end HodgeAtoms.Stack
