module
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-- The rank of a finite biproduct of vector bundles is the sum of
their ranks, evaluated at the same point. -/
theorem finiteLocallyFreeSheafRankSum {X : Scheme.{0}} {J : Type} [Fintype J]
    (V : J → FiniteLocallyFreeSheaf X) (p : X) :
    (biproduct V).rank p = ∑ j, (V j).rank p := by
  let U := (Scheme.Modules.isFiniteLocallyFree X).ι
  have hr {A B : FiniteLocallyFreeSheaf X} (e : A ≅ B) : A.rank p = B.rank p :=
    by rw [FiniteLocallyFreeSheaf.rank_eq_of_iso (E := A) (F := B) (U.mapIso e)]
  have h (n : ℕ) (W : Fin n → FiniteLocallyFreeSheaf X) :
      (biproduct W).rank p = ∑ j, (W j).rank p := by
    induction n with
    | zero =>
      have hz := U.map_isZero (Stacks.CategoryTheory.Limits.isZero_biproduct_of_isEmpty W)
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ by simp, Finset.sum_empty]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp hz p
    | succ n ih =>
      rw [hr (Stacks.CategoryTheory.Limits.biproductFinSuccIso n W),
        FiniteLocallyFreeSheaf.rank_biprod_apply, ih, Fin.sum_univ_succ]
  let e := (Fintype.equivFin J).symm
  rw [← hr (biproduct.reindex e V), h]
  exact Equiv.sum_comp e fun j => (V j).rank p

/-- The dual moving bundle plus the fixed cotangent has the rank of
the fixed component plus all moving multiplicities. -/
theorem seidelEvaluationRank (F : SmoothProjectiveComplexVariety) {J : Type} [Fintype J]
    (V : J → FiniteLocallyFreeSheaf F.scheme) (p : F.scheme) :
    letI : F.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨F.structureMap⟩
    let M := (biproduct V).dual.obj ⊞ F.scheme.relativeDifferentials ℂ
    ∃ h : Scheme.Modules.isFiniteLocallyFree F.scheme M,
      (FiniteLocallyFreeSheaf.rank (X := F.scheme) ⟨M, h⟩ p : ℤ) =
        (TopologicalSpace.dim F.over.left : ℤ) + ∑ j, ((V j).rank p : ℤ) := by
  let : F.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨F.structureMap⟩
  have : SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left)
      (F.scheme ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs
        (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.structureMap)
  have : Smooth (F.scheme ↘ Spec (CommRingCat.of ℂ)) := F.smooth
  intro M
  let A := (biproduct V).dual
  let B := FiniteLocallyFreeSheaf.relativeDifferentials ℂ F.scheme
  let e : (A ⊞ B).obj ≅ M := by
    change (A ⊞ B).obj ≅ A.obj ⊞ F.scheme.relativeDifferentials ℂ
    rw [← FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree F.scheme)).mapBiprod A B
  have h : Scheme.Modules.isFiniteLocallyFree F.scheme M :=
    (Scheme.Modules.isFiniteLocallyFree F.scheme).prop_of_iso e (A ⊞ B).property
  refine ⟨h, ?_⟩
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso (E := A ⊞ B) (F := ⟨M,h⟩) e,
    FiniteLocallyFreeSheaf.rank_biprod_apply]
  unfold A B
  rw [FiniteLocallyFreeSheaf.rank_dual_apply, finiteLocallyFreeSheafRankSum,
    FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ (TopologicalSpace.dim F.over.left)]
  simp [add_comm]

end HodgeAtoms
