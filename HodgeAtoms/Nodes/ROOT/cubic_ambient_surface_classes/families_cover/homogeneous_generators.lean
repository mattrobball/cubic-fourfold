module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Finiteness.Basic

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A homogeneous ideal of the standard graded polynomial ring over a Noetherian ring
has a finite list of homogeneous generators. -/
@[blueprint "projective_finite_homogeneous_generators"]
theorem projectiveFiniteHomogeneousGenerators {R : Type} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) R)) :
    ∃ (degrees : List ℕ) (g : Fin degrees.length → MvPolynomial (Fin n) R),
      (∀ j, (g j).IsHomogeneous degrees[j.val]) ∧
        Ideal.span (Set.range g) = I.toIdeal := by
  classical
  let P := MvPolynomial (Fin n) R
  let grading := homogeneousSubmodule (Fin n) R
  let S := {x : P // x ∈ I.toIdeal ∧ SetLike.IsHomogeneousElem grading x}
  let J (x : S) : Ideal P := Ideal.span {x.1}
  have hJ : I.toIdeal ≤ ⨆ x, J x := by
    intro x hx
    rw [← DirectSum.sum_support_decompose grading x]
    apply Ideal.sum_mem
    intro k _
    let xk : S := ⟨_, I.isHomogeneous k hx, SetLike.isHomogeneousElem_coe (DirectSum.decompose grading x k)⟩
    exact le_iSup J xk (Ideal.subset_span (Set.mem_singleton _))
  have hfg : I.toIdeal.FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact _).mp hfg).exists_finset_of_le_iSup J hJ
  let e := (Fintype.equivFin ↥s).symm
  choose degree hdegree using fun k => (e k).val.2.2
  let degrees := List.ofFn degree
  let index : Fin degrees.length ≃ Fin (Fintype.card ↥s) := finCongr (by simp [degrees])
  let g (k : Fin degrees.length) : P := (e (index k)).val.1
  refine ⟨degrees, g, ?_, le_antisymm ?_ ?_⟩
  · intro k
    change g k ∈ grading degrees[k.val]
    have hget : degrees[k.val] = degree (index k) := by
      simp only [degrees, List.getElem_ofFn]
      apply congrArg degree
      exact Fin.ext rfl
    rw [hget]
    exact hdegree (index k)
  · apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (e (index k)).val.2.1
  · refine hs.trans (iSup_le fun x => iSup_le fun hx => Ideal.span_le.mpr ?_)
    rw [Set.singleton_subset_iff]
    obtain ⟨k, hk⟩ := (index.trans e).surjective ⟨x, hx⟩
    exact Ideal.subset_span ⟨k, congrArg (fun y : ↥s => y.val.1) hk⟩

end HodgeAtoms
