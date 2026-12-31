module

public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.Kaehler.Hypersurface
public import Hironaka.Algebra.RegularSmooth.QuotientRegular
import Hironaka.Algebra.RegularSmooth.Cotangent
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

public section
open IsLocalRing KaehlerDifferential Module
open scoped TensorProduct

namespace HodgeAtoms

/-- The two local equations of the nonsmooth locus have independent linear terms:
their differentials must span a fibre of dimension at least two. -/
theorem qrrNodalLocal {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [IsRegularLocalRing A] [Module.Finite A Ω[A⁄R]]
    (J : Ideal A) (hJ : J = TauCeti.fittingIdeal A Ω[A⁄R] 1)
    (hp : J ≠ ⊤) (hu : Algebra.FormallyUnramified R (A ⧸ J))
    (hs : ∃ a b : A, J = Ideal.span {a,b}) :
    IsRegularLocalRing (A ⧸ J) ∧ ringKrullDim (A ⧸ J) + 2 = ringKrullDim A := by
  classical
  obtain ⟨a,b,hab⟩ := hs
  let v : Fin 2 → A := ![a,b]
  have hv : Ideal.span (Set.range v) = J := by
    rw [hab]
    congr 1
    ext x
    simp [v, eq_comm, or_comm]
  have hm : J ≤ maximalIdeal A := le_maximalIdeal hp
  have hvm (i : Fin 2) : v i ∈ maximalIdeal A := by
    apply hm
    rw [← hv]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hd : 1 < finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄R]) := by
    rw [← TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank, ← hJ, Ideal.map_eq_bot_iff_le_ker,
      ker_algebraMap_residueField]
    exact hm
  have : Algebra.FormallyUnramified R (A ⧸ Ideal.span (Set.range v)) := hv.symm ▸ hu
  have hspan := TauCeti.span_one_tmul_D_eq_top_of_formallyUnramified (K := R)
    (Set.range v) (ResidueField A) (by
      rintro _ ⟨i,rfl⟩
      exact (residue_eq_zero_iff _).mpr (hvm i))
  rw [← Set.range_comp] at hspan
  have hli : LinearIndependent (ResidueField A)
      (fun i => (maximalIdeal A).toCotangent ⟨v i, hvm i⟩) := by
    apply LinearIndependent.of_comp (cotangentSpaceToTensor R A)
    simp only [Function.comp_def, cotangentSpaceToTensor_toCotangent]
    exact linearIndependent_of_top_le_span_of_card_le_finrank hspan.ge
      (by rw [Fintype.card_fin]; exact hd)
  have h := IsRegularLocalRing.quotient_span_range_of_linearIndependent v hvm hli
  rw [hv, Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

end HodgeAtoms
